import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP09

open scoped BigOperators
noncomputable section

namespace F260
namespace Stream
noncomputable section
open Finset PackedWord WheelCert HistSieve RowSieve UBound PowerEngine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
theorem checkJumpLoop_sound {sp : ModSpec} (hsv : SpecValid sp) {c step0 scLP scLN scHP scHN : ℕ} {segs : List (ℕ × ℕ)} :
    ∀ (fuel n off j0 dCur : ℕ) (cur cur' : LongEntry) (rem rem' : List (ℕ × LongEntry))
      (fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN : ℕ → ℕ),
      n ≤ KW →
      (∀ u < n, fX u < 2 ^ 40 ∧ fXp u < 2 ^ 40 ∧ fXn u < 2 ^ 40) →
      (∀ u < n, fX u = MicroGrid.node0 (j0 + step0 * u)) →
      (∀ u, u + 1 < n → fXp (u + 1) = fX u) →
      (∀ u < n, fXp u ≤ fX u ∧ 7000000000 ≤ fX u ∧ fX u ≤ XMAX) →
      (∀ u < n, j0 + step0 * u ≤ 15000000) → jlo0Const ≤ j0 →
      JumpTableValid sp c ((dCur, cur) :: rem) →
      (0 < n → dCur ≤ fX 0 / (BCUT + 1)) →
      (∀ u < n, ShortAt0 sp c (j0 + step0 * u)
        (fAlP u) (fAlN u) (fBlP u) (fBlN u) (fAhP u) (fAhN u) (fBhP u) (fBhN u) scLP scLN scHP scHN) →
      checkJumpLoop sp step0 segs fuel n off j0 (fXp 0)
        (word (2 ^ 128) n fX)
        (word (2 ^ 128) n (fun u => (512 * (j0 + step0 * u) + 255 - LDEN) * fX u))
        (word (2 ^ 128) n (fun u => ((S0Lo sp * fXn u) <<< 28) + ((scLN + (j0 + step0 * u) * fAlN u + fBlN u) <<< 28)))
        (word (2 ^ 128) n (fun u => (scLP + (j0 + step0 * u) * fAlP u + fBlP u) <<< 28))
        (word (2 ^ 128) n (fun u => (scHP + (j0 + step0 * u) * fAhP u + fBhP u) <<< 28))
        (word (2 ^ 128) n (fun u => (((S0_0 / sp.phi) * fXp u) <<< 28) + ((scHN + (j0 + step0 * u) * fAhN u + fBhN u) <<< 28)))
        cur rem = some (cur', rem') →
      ∃ dCur', JumpTableValid sp c ((dCur', cur') :: rem') ∧
        (0 < n → dCur' ≤ fX (n - 1) / (BCUT + 1)) ∧
        ∀ u < n,
          (fXn u : ℝ) / (sp.phi : ℝ) - 4 * √(fX u : ℝ) ≤ psiMod (fX u) sp.q (elemIdx sp c) ∧
          psiMod (fX u) sp.q (elemIdx sp c) ≤ (fXp u : ℝ) / (sp.phi : ℝ) + 4 * √(fXp u : ℝ) := by
  intro fuel; induction fuel with
  | zero =>
    intro n _ _ dCur cur cur' rem rem' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hjtv _ _ hrun
    cases n with
    | zero =>
      simp only [checkJumpLoop, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun; exact ⟨dCur, hjtv, fun h => by omega, fun _ h => by omega⟩
    | succ _ => simp [checkJumpLoop] at hrun
  | succ fuel ih =>
    intro n off j0 dCur cur cur' rem rem' fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN
      hnK hX40 hX_id hchain hmono hj15 hjlo hjtv hdle hshort hrun
    cases n with
    | zero =>
      simp only [checkJumpLoop, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun; exact ⟨dCur, hjtv, fun h => by omega, fun _ h => by omega⟩
    | succ n' =>
      rw [checkJumpLoop_succ] at hrun
      set n := n' + 1
      dsimp only at hrun
      have hn0 : 0 < n := Nat.zero_lt_succ n'
      have hX_mono : ∀ a b, a ≤ b → b < n → fX a ≤ fX b := fun a b hab hb => by
        induction hab with
        | refl => exact le_rfl
        | @step m _ ihm => exact (ihm (by omega)).trans (by rw [← hchain m hb]; exact (hmono (m + 1) hb).1)
      have hd_DM : ∀ u < n, fX u / (BCUT + 1) ≤ DMAX := fun u hu => by
        have := (hmono u hu).2.2; unfold XMAX BCUT DMAX at *; omega
      have hlt := seg_words_lt hX40 hj15 hshort
      have hx0 : word (2 ^ 128) n fX &&& (rad128 - 1) = fX 0 := by
        have := laneW_eq (n := n) (fun u hu => (hlt u hu).1) hn0; simpa [laneW] using this
      rw [hx0] at hrun
      have hadv := advanceLong_sound hjtv (hdle hn0) (hd_DM 0 hn0)
      rcases hadv_eq : advanceLong (fX 0 / (BCUT + 1)) cur rem with ⟨cur1, rem1⟩
      rw [hadv_eq] at hadv hrun
      obtain ⟨d1, hd1_le, hjtv1, _⟩ := hadv
      cases rem1 with
      | nil =>
        dsimp only at hrun
        obtain ⟨hcs, hsome⟩ := ite_some_eq hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome; obtain ⟨rfl, rfl⟩ := hsome
        have hlong : ∀ u < n, LongEntryValid sp c (fX u / (BCUT + 1)) cur1 := fun u hu =>
          hjtv1 _ (hd1_le.trans (Nat.div_le_div_right (hX_mono 0 u (Nat.zero_le _) hu))) (hd_DM u hu)
        exact ⟨d1, hjtv1, fun _ => hd1_le.trans (Nat.div_le_div_right (hX_mono 0 (n - 1) (Nat.zero_le _) (by omega))),
          checkConstSeg_sound hsv 11 n j0 fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN
            hn0 hnK hX40 hX_id hchain hmono hj15 hjlo hlong hshort hcs⟩
      | cons nxt rest =>
        rcases nxt with ⟨dNext, eNext⟩
        dsimp only at hrun
        have hxL : word (2 ^ 128) n fX >>> (128 * (n - 1)) = fX (n - 1) := by
          have h := word_div_lanes (w := 128) (M := n) (k := n - 1) (Nat.sub_le ..) fX (fun u hu => (hlt u hu).1)
          rw [show n - (n - 1) = 1 by omega] at h; simpa [word] using h
        rw [hxL] at hrun
        rcases ite_branch_some hrun with ⟨hno, hrun1⟩ | ⟨_, hrun2⟩
        · have hdHi_lt : fX (n - 1) / (BCUT + 1) < dNext := Nat.le_of_ble_eq_true hno
          obtain ⟨hcs, hsome⟩ := ite_some_eq hrun1
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome; obtain ⟨rfl, rfl⟩ := hsome
          have hlong : ∀ u < n, LongEntryValid sp c (fX u / (BCUT + 1)) cur1 := fun u hu =>
            hjtv1.1 _ (hd1_le.trans (Nat.div_le_div_right (hX_mono 0 u (Nat.zero_le _) hu)))
              (lt_of_le_of_lt (Nat.div_le_div_right (hX_mono u (n - 1) (by omega) (by omega))) hdHi_lt)
          exact ⟨d1, hjtv1, fun _ => hd1_le.trans (Nat.div_le_div_right (hX_mono 0 (n - 1) (Nat.zero_le _) (by omega))),
            checkConstSeg_sound hsv 11 n j0 fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN
              hn0 hnK hX40 hX_id hchain hmono hj15 hjlo hlong hshort hcs⟩
        · set seg := pickSeg (word (2 ^ 128) n fX) segs dNext off n
          obtain ⟨hsg, hrun3⟩ := ite_some_eq hrun2
          simp only [Bool.and_eq_true] at hsg
          have hseg1 : 1 ≤ seg := Nat.le_of_ble_eq_true hsg.1.1
          have hsegn : seg < n := Nat.le_of_ble_eq_true hsg.1.2
          have hsegd : fX (seg - 1) / (BCUT + 1) < dNext := by
            have := Nat.le_of_ble_eq_true hsg.2
            rwa [laneW_eq (fun u hu => (hlt u hu).1) (by omega)] at this
          obtain ⟨hcs, hrec⟩ := ite_some_eq hrun3
          rw [word_mod_lanes hsegn.le _ (fun u hu => (hlt u hu).1),
              word_mod_lanes hsegn.le _ (fun u hu => (hlt u hu).2.1),
              word_mod_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.1),
              word_mod_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.2.1),
              word_mod_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.2.2.1),
              word_mod_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.2.2.2)] at hcs
          have hlong1 : ∀ u < seg, LongEntryValid sp c (fX u / (BCUT + 1)) cur1 := fun u hu =>
            hjtv1.1 _ (hd1_le.trans (Nat.div_le_div_right (hX_mono 0 u (Nat.zero_le _) (by omega))))
              (lt_of_le_of_lt (Nat.div_le_div_right (hX_mono u (seg - 1) (by omega) (by omega))) hsegd)
          have hl := checkConstSeg_sound hsv 11 seg j0 fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN
            (by omega) (by omega)
            (fun u hu => hX40 u (by omega)) (fun u hu => hX_id u (by omega))
            (fun u hu => hchain u (by omega)) (fun u hu => hmono u (by omega))
            (fun u hu => hj15 u (by omega)) hjlo hlong1 (fun u hu => hshort u (by omega)) hcs
          have hjr : ∀ u, j0 + step0 * seg + step0 * u = j0 + step0 * (seg + u) := fun u => by ring
          have hxp1 : laneW (word (2 ^ 128) n fX) (seg - 1) = fXp (seg + 0) := by
            rw [laneW_eq (fun u hu => (hlt u hu).1) (by omega), add_zero]
            have := hchain (seg - 1) (by omega); rw [show seg - 1 + 1 = seg by omega] at this; exact this.symm
          rw [hxp1,
              word_div_lanes hsegn.le _ (fun u hu => (hlt u hu).1),
              word_div_lanes hsegn.le _ (fun u hu => (hlt u hu).2.1),
              word_div_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.1),
              word_div_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.2.1),
              word_div_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.2.2.1),
              word_div_lanes hsegn.le _ (fun u hu => (hlt u hu).2.2.2.2.2)] at hrec
          simp only [← hjr] at hrec
          obtain ⟨d2, hjtv2, hd2, hr⟩ := ih (n - seg) (off + seg) (j0 + step0 * seg) d1 cur1 cur' ((dNext, eNext) :: rest) rem'
            (fun u => fX (seg + u)) (fun u => fXp (seg + u)) (fun u => fXn (seg + u))
            (fun u => fAlP (seg + u)) (fun u => fAlN (seg + u)) (fun u => fBlP (seg + u)) (fun u => fBlN (seg + u))
            (fun u => fAhP (seg + u)) (fun u => fAhN (seg + u)) (fun u => fBhP (seg + u)) (fun u => fBhN (seg + u))
            (by omega)
            (fun u hu => hX40 _ (by omega)) (fun u hu => by rw [hjr]; exact hX_id _ (by omega))
            (fun u hu => by rw [show seg + (u + 1) = (seg + u) + 1 by omega]; exact hchain _ (by omega))
            (fun u hu => hmono _ (by omega)) (fun u hu => by rw [hjr]; exact hj15 _ (by omega))
            (by omega) hjtv1
            (fun _ => hd1_le.trans (Nat.div_le_div_right (hX_mono 0 (seg + 0) (Nat.zero_le _) (by omega))))
            (fun u hu => by rw [hjr]; exact hshort _ (by omega)) hrec
          refine ⟨d2, hjtv2, fun _ => ?_, fun u hu => ?_⟩
          · simpa only [show seg + (n - seg - 1) = n - 1 by omega] using hd2 (by omega)
          · by_cases hul : u < seg
            · exact hl u hul
            · simpa only [show seg + (u - seg) = u by omega] using hr (u - seg) (by omega)


theorem mkChunkPrep_xlLo (sp : ModSpec) (logDs : List (ℕ × ℤ × ℕ × ℕ)) (kc : KnotChunk) :
    (mkChunkPrep sp logDs kc).xlLo = (512 * kc.j0Base + 255 - LDEN) * kc.X + 512 * sp.st0 * kc.mulX := rfl

theorem mkChunkPrep_s0pXn (sp : ModSpec) (logDs : List (ℕ × ℤ × ℕ × ℕ)) (kc : KnotChunk) :
    (mkChunkPrep sp logDs kc).s0pXn = (S0Lo sp * kc.Xnext) <<< 28 := rfl

theorem mkChunkPrep_s0pXp (sp : ModSpec) (logDs : List (ℕ × ℤ × ℕ × ℕ)) (kc : KnotChunk) :
    (mkChunkPrep sp logDs kc).s0pXp = (S0_0 / sp.phi * kc.Xprev) <<< 28 := rfl


theorem checkTopChunk_sound {sp : ModSpec} (hsv : SpecValid sp) {c step0 scLP scLN scHP scHN dCur : ℕ} {kc : KnotChunk} {p : ChunkPrep}
    (hpx : p.xlLo = (512 * kc.j0Base + 255 - LDEN) * kc.X + 512 * step0 * kc.mulX)
    (hpn : p.s0pXn = (S0Lo sp * kc.Xnext) <<< 28)
    (hpp : p.s0pXp = (S0_0 / sp.phi * kc.Xprev) <<< 28)
    {cur cur' : LongEntry} {rem rem' : List (ℕ × LongEntry)}
    {fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN : ℕ → ℕ}
    (hv : kc.validCnt ≤ KW)
    (hX : kc.X = word (2 ^ 128) KW fX)
    (hmulX : kc.mulX = word (2 ^ 128) KW (fun u => u * fX u))
    (hXp : kc.Xprev = word (2 ^ 128) KW fXp)
    (hXn : kc.Xnext = word (2 ^ 128) KW fXn)
    (hX40 : ∀ u < KW, fX u < 2 ^ 40 ∧ fXp u < 2 ^ 40 ∧ fXn u < 2 ^ 40)
    (hSbd : ∀ u < KW, fAlP u < 2 ^ 128 ∧ fAlN u < 2 ^ 128 ∧ fBlP u < 2 ^ 128 ∧ fBlN u < 2 ^ 128 ∧
      fAhP u < 2 ^ 128 ∧ fAhN u < 2 ^ 128 ∧ fBhP u < 2 ^ 128 ∧ fBhN u < 2 ^ 128)
    (hX_id : ∀ u < KW, fX u = MicroGrid.node0 (kc.j0Base + step0 * u))
    (hchain : ∀ u, u + 1 < KW → fXp (u + 1) = fX u)
    (hmono : ∀ u < kc.validCnt, fXp u ≤ fX u ∧ 7000000000 ≤ fX u ∧ fX u ≤ XMAX)
    (hj15 : ∀ u < kc.validCnt, kc.j0Base + step0 * u ≤ 15000000)
    (hjlo : jlo0Const ≤ kc.j0Base)
    (hjtv : JumpTableValid sp c ((dCur, cur) :: rem))
    (hdle : 0 < kc.validCnt → dCur ≤ fX 0 / (BCUT + 1))
    (hshort : ∀ u < kc.validCnt, ShortAt0 sp c (kc.j0Base + step0 * u)
      (fAlP u) (fAlN u) (fBlP u) (fBlN u) (fAhP u) (fAhN u) (fBhP u) (fBhN u) scLP scLN scHP scHN)
    (hrun : checkTopChunk sp step0 scLP scLN scHP scHN kc p
      (word (2 ^ 128) KW fAlP) (word (2 ^ 128) KW fAlN)
      (word (2 ^ 128) KW fBlP) (word (2 ^ 128) KW fBlN)
      (word (2 ^ 128) KW fAhP) (word (2 ^ 128) KW fAhN)
      (word (2 ^ 128) KW fBhP) (word (2 ^ 128) KW fBhN) cur rem = some (cur', rem')) :
    ∃ dCur', JumpTableValid sp c ((dCur', cur') :: rem') ∧
      (0 < kc.validCnt → dCur' ≤ fX (kc.validCnt - 1) / (BCUT + 1)) ∧
      ∀ u < kc.validCnt,
        (fXn u : ℝ) / (sp.phi : ℝ) - 4 * √(fX u : ℝ) ≤ psiMod (fX u) sp.q (elemIdx sp c) ∧
        psiMod (fX u) sp.q (elemIdx sp c) ≤ (fXp u : ℝ) / (sp.phi : ℝ) + 4 * √(fXp u : ℝ) := by
  unfold checkTopChunk at hrun; dsimp only at hrun; rw [hpx, hpn, hpp] at hrun
  rcases ite_branch_some hrun with ⟨h0, hsome⟩ | ⟨hn0b, hbody⟩
  · have hvc0 := Nat.eq_of_beq_eq_true h0
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome; obtain ⟨rfl, rfl⟩ := hsome
    exact ⟨dCur, hjtv, fun h => by omega, fun _ h => by omega⟩
  · have hvc0 : 0 < kc.validCnt := by
      by_contra h; have : Nat.beq kc.validCnt 0 = true := by rw [show kc.validCnt = 0 by omega]; rfl
      simp [this] at hn0b
    have hmul_eq : ∀ f : ℕ → ℕ, (∀ u < KW, f u < 2 ^ 118) →
        mulIdxP KPOW (word (2 ^ 128) KW f) = word (2 ^ 128) KW (fun u => u * f u) := fun f hf =>
      mulIdxP_eq (p := KPOW) le_rfl hf
    have hmul_mod : ∀ (f : ℕ → ℕ) (n : ℕ), n ≤ KW → (∀ u < KW, f u < 2 ^ 128) → (∀ u < n, f u < 2 ^ 118) →
        mulIdxP KPOW (word (2 ^ 128) KW f) % (2 ^ 128) ^ n = word (2 ^ 128) n (fun u => u * f u) := by
      intro f n hn hf hfn
      have hpad : ∀ k ≤ 10, mulIdxP k (word (2 ^ 128) KW f) % (2 ^ 128) ^ n =
          word (2 ^ 128) n (fun u => (u % 2 ^ k) * f u) := fun k => by
        induction k with
        | zero =>
          intro _; simp only [mulIdxP, Nat.zero_mod, pow_zero, Nat.mod_one, zero_mul, word, sum_const_zero]
        | succ k ih =>
          intro hk
          unfold mulIdxP
          rw [Nat.add_mod, ih (by omega), iMTab_eq (by omega)]
          have hand : word (2 ^ 128) KW f &&& word (2 ^ 128) KW (fun u => if u.testBit k then 2 ^ 128 - 1 else 0) =
              word (2 ^ 128) KW (fun u => if u.testBit k then f u else 0) := by
            rw [word_and _ _ hf (fun _ _ => by split_ifs <;> decide)]
            exact word_congr fun u hu => by
              split_ifs
              · exact Nat.and_two_pow_sub_one_of_lt_two_pow (hf u hu)
              · exact Nat.and_zero _
          rw [hand, word128_shiftLeft, word_split (2 ^ 128) KW n hn, Nat.add_mul_mod_self_left]
          have hsum_eq : word (2 ^ 128) n (fun u => (u % 2 ^ k) * f u) +
              word (2 ^ 128) n (fun u => (if u.testBit k then f u else 0) <<< k) =
              word (2 ^ 128) n (fun u => (u % 2 ^ (k + 1)) * f u) := by
            rw [word_add]; refine word_congr fun u _ => ?_
            have hmod_step : u % 2 ^ (k + 1) = u % 2 ^ k + (u.testBit k).toNat * 2 ^ k := by
              rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
              rcases (by omega : (u / 2 ^ k) % 2 = 0 ∨ (u / 2 ^ k) % 2 = 1) with h | h <;> simp [h]
            rw [hmod_step, add_mul]; congr 1
            cases u.testBit k <;> simp [Nat.shiftLeft_eq, mul_comm]
          have hbd_r : word (2 ^ 128) n (fun u => (if u.testBit k then f u else 0) <<< k) < (2 ^ 128) ^ n :=
            word_bound _ _ _ (Nat.two_pow_pos 128) fun u hu => by
              split_ifs
              · rw [Nat.shiftLeft_eq]
                have hk10 : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
                exact (Nat.mul_lt_mul_of_pos_right (hfn u hu) (Nat.two_pow_pos k)).trans_le
                  ((Nat.mul_le_mul_left _ hk10).trans (by decide))
              · simp
          have hbd_s : word (2 ^ 128) n (fun u => (u % 2 ^ (k + 1)) * f u) < (2 ^ 128) ^ n :=
            word_bound _ _ _ (Nat.two_pow_pos 128) fun u hu => by
              have hml : u % 2 ^ (k + 1) < 2 ^ 10 :=
                (Nat.mod_lt u (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
              exact (Nat.mul_lt_mul'' hml (hfn u hu)).trans_le (by decide)
          rw [Nat.mod_eq_of_lt hbd_r, hsum_eq, Nat.mod_eq_of_lt hbd_s]
      rw [hpad 10 le_rfl]
      exact word_congr fun u hu => by rw [show (2 : ℕ) ^ 10 = KW by decide, Nat.mod_eq_of_lt (lt_of_lt_of_le hu hn)]
    have hmod_and : ∀ x, x &&& (((1 : ℕ) <<< (128 * kc.validCnt)) - 1) = x % (2 ^ 128) ^ kc.validCnt := fun x => by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pow_mul]
    have hword_low : ∀ (g : ℕ → ℕ), (∀ u < kc.validCnt, g u < 2 ^ 128) →
        word (2 ^ 128) KW g % (2 ^ 128) ^ kc.validCnt = word (2 ^ 128) kc.validCnt g := fun g hg => by
      rw [word_split (2 ^ 128) KW kc.validCnt hv, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (word_bound _ _ _ (Nat.two_pow_pos 128) hg)]
    have hlt := seg_words_lt (c := c) (step0 := step0) (j0 := kc.j0Base) (scLP := scLP) (scLN := scLN)
      (scHP := scHP) (scHN := scHN) (fun u hu => hX40 u (by omega)) hj15 hshort
    have hxl_id : ∀ u < kc.validCnt,
        (512 * kc.j0Base + 255 - LDEN) * fX u + 512 * step0 * (u * fX u) =
          (512 * (kc.j0Base + step0 * u) + 255 - LDEN) * fX u := fun u _ => by
      have hld : LDEN ≤ 512 * kc.j0Base + 255 := by unfold LDEN jlo0Const at *; omega
      rw [Nat.sub_mul, Nat.sub_mul]
      have : (512 * kc.j0Base + 255) * fX u + 512 * step0 * (u * fX u) =
          (512 * (kc.j0Base + step0 * u) + 255) * fX u := by ring
      have : LDEN * fX u ≤ (512 * kc.j0Base + 255) * fX u := Nat.mul_le_mul_right _ hld
      omega
    have hxp0_eq : kc.Xprev &&& (rad128 - 1) = fXp 0 := by
      rw [hXp]; have := laneW_eq (n := KW) (fun u hu => (hX40 u hu).2.1.trans (by decide)) (by decide : 0 < KW)
      simpa [laneW] using this
    have hsh_mod : ∀ (sc : ℕ) (fA fB : ℕ → ℕ),
        (∀ u < KW, fA u < 2 ^ 128) → (∀ u < kc.validCnt, fA u < 2 ^ 66) →
        (∀ u < kc.validCnt, (sc + (kc.j0Base + step0 * u) * fA u + fB u) <<< 28 < 2 ^ 128) →
        ((onesTab KPOW * sc + kc.j0Base * word (2 ^ 128) KW fA + step0 * mulIdxP KPOW (word (2 ^ 128) KW fA) +
          word (2 ^ 128) KW fB) <<< 28) % (2 ^ 128) ^ kc.validCnt =
        word (2 ^ 128) kc.validCnt (fun u => (sc + (kc.j0Base + step0 * u) * fA u + fB u) <<< 28) := by
      intro sc fA fB hA128 hA66 hbd
      have hbase_bd : ∀ u < kc.validCnt, sc + (kc.j0Base + step0 * u) * fA u + fB u < 2 ^ 128 := fun u hu => by
        have := hbd u hu; rw [Nat.shiftLeft_eq] at this; exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 28)) this
      have hmul_mr : ∀ a b m, (a * b) % m = (a * (b % m)) % m := fun a b m => (Nat.mul_mod_mod a b m).symm
      have hmul_ml : ∀ a b m, (a * b) % m = ((a % m) * b) % m := fun a b m => (Nat.mod_mul_mod a b m).symm
      have hadd_mb : ∀ a b m, (a + b) % m = ((a % m) + (b % m)) % m := fun a b m => Nat.add_mod a b m
      have hm_in : (onesTab KPOW * sc + kc.j0Base * word (2 ^ 128) KW fA + step0 * mulIdxP KPOW (word (2 ^ 128) KW fA) +
          word (2 ^ 128) KW fB) % (2 ^ 128) ^ kc.validCnt =
          word (2 ^ 128) kc.validCnt (fun u => sc + (kc.j0Base + step0 * u) * fA u + fB u) := by
        rw [onesTab_mul_eq (p := KPOW) le_rfl, show (2 : ℕ) ^ KPOW = KW by decide]
        have h1 : word (2 ^ 128) KW (fun _ => sc) % (2 ^ 128) ^ kc.validCnt =
            word (2 ^ 128) kc.validCnt (fun _ => sc) % (2 ^ 128) ^ kc.validCnt := by
          rw [word_split (2 ^ 128) KW kc.validCnt hv, Nat.add_mul_mod_self_left]
        have h2 : (kc.j0Base * word (2 ^ 128) KW fA) % (2 ^ 128) ^ kc.validCnt =
            (kc.j0Base * word (2 ^ 128) kc.validCnt fA) % (2 ^ 128) ^ kc.validCnt := by
          rw [hmul_mr kc.j0Base (word _ KW fA), word_split (2 ^ 128) KW kc.validCnt hv, Nat.add_mul_mod_self_left, ← hmul_mr]
        have h3 : (step0 * mulIdxP KPOW (word (2 ^ 128) KW fA)) % (2 ^ 128) ^ kc.validCnt =
            (step0 * word (2 ^ 128) kc.validCnt (fun u => u * fA u)) % (2 ^ 128) ^ kc.validCnt := by
          rw [hmul_mr step0 (mulIdxP ..), hmul_mod fA kc.validCnt hv hA128 (fun u hu => (hA66 u hu).trans (by decide))]
        have h4 : word (2 ^ 128) KW fB % (2 ^ 128) ^ kc.validCnt =
            word (2 ^ 128) kc.validCnt fB % (2 ^ 128) ^ kc.validCnt := by
          rw [word_split (2 ^ 128) KW kc.validCnt hv, Nat.add_mul_mod_self_left]
        rw [hadd_mb, h4, hadd_mb (_ + _), h3, hadd_mb (word _ KW _), h1, h2]
        simp only [Nat.add_mod_mod, Nat.mod_add_mod]
        simp only [word_mul_left, word_add]
        have hcon : word (2 ^ 128) kc.validCnt (fun u => sc + kc.j0Base * fA u + step0 * (u * fA u) + fB u) =
            word (2 ^ 128) kc.validCnt (fun u => sc + (kc.j0Base + step0 * u) * fA u + fB u) :=
          word_congr fun u _ => by ring
        rw [hcon, Nat.mod_eq_of_lt (word_bound _ _ _ (Nat.two_pow_pos 128) hbase_bd)]
      rw [Nat.shiftLeft_eq, hmul_ml _ (2 ^ 28), hm_in, ← Nat.shiftLeft_eq, word128_shiftLeft,
          Nat.mod_eq_of_lt (word_bound _ _ _ (Nat.two_pow_pos 128) hbd)]
    have hX_m : kc.X % (2 ^ 128) ^ kc.validCnt = word (2 ^ 128) kc.validCnt fX := by
      rw [hX]; exact hword_low fX (fun u hu => (hlt u hu).1)
    have hxl_m : ((512 * kc.j0Base + 255 - LDEN) * kc.X + 512 * step0 * kc.mulX) % (2 ^ 128) ^ kc.validCnt =
        word (2 ^ 128) kc.validCnt (fun u => (512 * (kc.j0Base + step0 * u) + 255 - LDEN) * fX u) := by
      rw [hX, hmulX, word_mul_left, word_mul_left, word_add,
          word_split (2 ^ 128) KW kc.validCnt hv, Nat.add_mul_mod_self_left]
      rw [word_congr (f := fun u => (512 * kc.j0Base + 255 - LDEN) * fX u + 512 * step0 * (u * fX u)) hxl_id,
          Nat.mod_eq_of_lt (word_bound _ _ _ (Nat.two_pow_pos 128) (fun u hu => (hlt u hu).2.1))]
    have hsLP_m := hsh_mod scLP fAlP fBlP (fun u hu => (hSbd u hu).1) (fun u hu => (hshort u hu).1)
      (fun u hu => (hlt u hu).2.2.2.1)
    have hsLN_m := hsh_mod scLN fAlN fBlN (fun u hu => (hSbd u hu).2.1) (fun u hu => (hshort u hu).2.1)
      (fun u hu => lt_of_le_of_lt (Nat.le_add_left ..) (hlt u hu).2.2.1)
    have hsHP_m := hsh_mod scHP fAhP fBhP (fun u hu => (hSbd u hu).2.2.2.2.1) (fun u hu => (hshort u hu).2.2.2.2.1)
      (fun u hu => (hlt u hu).2.2.2.2.1)
    have hsHN_m := hsh_mod scHN fAhN fBhN (fun u hu => (hSbd u hu).2.2.2.2.2.1) (fun u hu => (hshort u hu).2.2.2.2.2.1)
      (fun u hu => lt_of_le_of_lt (Nat.le_add_left ..) (hlt u hu).2.2.2.2.2)
    have hlLo_m : (((S0Lo sp * kc.Xnext) <<< 28) +
          ((onesTab KPOW * scLN + kc.j0Base * word (2 ^ 128) KW fAlN + step0 * mulIdxP KPOW (word (2 ^ 128) KW fAlN) +
            word (2 ^ 128) KW fBlN) <<< 28)) % (2 ^ 128) ^ kc.validCnt =
        word (2 ^ 128) kc.validCnt (fun u => ((S0Lo sp * fXn u) <<< 28) + ((scLN + (kc.j0Base + step0 * u) * fAlN u + fBlN u) <<< 28)) := by
      rw [Nat.add_mod, hsLN_m, hXn, word_mul_left, word128_shiftLeft,
          hword_low _ (fun u hu => lt_of_le_of_lt (Nat.le_add_right ..) (hlt u hu).2.2.1),
          word_add, Nat.mod_eq_of_lt (word_bound _ _ _ (Nat.two_pow_pos 128) (fun u hu => (hlt u hu).2.2.1))]
    have hrHi_m : (((S0_0 / sp.phi * kc.Xprev) <<< 28) +
          ((onesTab KPOW * scHN + kc.j0Base * word (2 ^ 128) KW fAhN + step0 * mulIdxP KPOW (word (2 ^ 128) KW fAhN) +
            word (2 ^ 128) KW fBhN) <<< 28)) % (2 ^ 128) ^ kc.validCnt =
        word (2 ^ 128) kc.validCnt (fun u => ((S0_0 / sp.phi * fXp u) <<< 28) + ((scHN + (kc.j0Base + step0 * u) * fAhN u + fBhN u) <<< 28)) := by
      rw [Nat.add_mod, hsHN_m, hXp, word_mul_left, word128_shiftLeft,
          hword_low _ (fun u hu => lt_of_le_of_lt (Nat.le_add_right ..) (hlt u hu).2.2.2.2.2),
          word_add, Nat.mod_eq_of_lt (word_bound _ _ _ (Nat.two_pow_pos 128) (fun u hu => (hlt u hu).2.2.2.2.2))]
    have hrun_norm : checkJumpLoop sp step0 p.segs KW kc.validCnt 0 kc.j0Base (fXp 0)
        (word (2 ^ 128) kc.validCnt fX)
        (word (2 ^ 128) kc.validCnt (fun u => (512 * (kc.j0Base + step0 * u) + 255 - LDEN) * fX u))
        (word (2 ^ 128) kc.validCnt (fun u => ((S0Lo sp * fXn u) <<< 28) + ((scLN + (kc.j0Base + step0 * u) * fAlN u + fBlN u) <<< 28)))
        (word (2 ^ 128) kc.validCnt (fun u => (scLP + (kc.j0Base + step0 * u) * fAlP u + fBlP u) <<< 28))
        (word (2 ^ 128) kc.validCnt (fun u => (scHP + (kc.j0Base + step0 * u) * fAhP u + fBhP u) <<< 28))
        (word (2 ^ 128) kc.validCnt (fun u => ((S0_0 / sp.phi * fXp u) <<< 28) + ((scHN + (kc.j0Base + step0 * u) * fAhN u + fBhN u) <<< 28)))
        cur rem = some (cur', rem') := by
      rw [hxp0_eq] at hbody
      rcases ite_branch_some hbody with ⟨hfull, h1⟩ | ⟨_, h2⟩
      · have hve := Nat.eq_of_beq_eq_true hfull
        have hlt_eq : ∀ (x : ℕ) (g : ℕ → ℕ), x < (2 ^ 128) ^ kc.validCnt → x % (2 ^ 128) ^ kc.validCnt = word (2 ^ 128) kc.validCnt g →
            x = word (2 ^ 128) kc.validCnt g := fun _ _ hlt' hm => (Nat.mod_eq_of_lt hlt').symm.trans hm
        have hsh_lt : ∀ (sc : ℕ) (fA fB : ℕ → ℕ),
            (∀ u < KW, fA u < 2 ^ 66) →
            (∀ u < KW, (sc + (kc.j0Base + step0 * u) * fA u + fB u) <<< 28 < 2 ^ 128) →
            ((onesTab KPOW * sc + kc.j0Base * word (2 ^ 128) KW fA + step0 * mulIdxP KPOW (word (2 ^ 128) KW fA) +
              word (2 ^ 128) KW fB) <<< 28) < (2 ^ 128) ^ KW := fun sc fA fB hA hB => by
          rw [onesTab_mul_eq (p := KPOW) le_rfl, show (2 : ℕ) ^ KPOW = KW by decide,
              hmul_eq fA (fun u hu => (hA u hu).trans (by decide))]
          simp only [word_mul_left, word_add, word128_shiftLeft]
          exact word_bound _ _ _ (Nat.two_pow_pos 128) fun u hu => by
            simpa only [show sc + kc.j0Base * fA u + step0 * (u * fA u) + fB u = sc + (kc.j0Base + step0 * u) * fA u + fB u by ring] using hB u hu
        have hsLP_e : ((onesTab KPOW * scLP + kc.j0Base * word (2 ^ 128) KW fAlP + step0 * mulIdxP KPOW (word (2 ^ 128) KW fAlP) +
            word (2 ^ 128) KW fBlP) <<< 28) = word (2 ^ 128) kc.validCnt (fun u => (scLP + (kc.j0Base + step0 * u) * fAlP u + fBlP u) <<< 28) :=
          hlt_eq _ _ (by rw [hve]; exact hsh_lt scLP fAlP fBlP (fun u hu => (hshort u (by omega)).1) (fun u hu => (hlt u (by omega)).2.2.2.1)) hsLP_m
        have hsHP_e : ((onesTab KPOW * scHP + kc.j0Base * word (2 ^ 128) KW fAhP + step0 * mulIdxP KPOW (word (2 ^ 128) KW fAhP) +
            word (2 ^ 128) KW fBhP) <<< 28) = word (2 ^ 128) kc.validCnt (fun u => (scHP + (kc.j0Base + step0 * u) * fAhP u + fBhP u) <<< 28) :=
          hlt_eq _ _ (by rw [hve]; exact hsh_lt scHP fAhP fBhP (fun u hu => (hshort u (by omega)).2.2.2.2.1) (fun u hu => (hlt u (by omega)).2.2.2.2.1)) hsHP_m
        have hsLN_e : ((onesTab KPOW * scLN + kc.j0Base * word (2 ^ 128) KW fAlN + step0 * mulIdxP KPOW (word (2 ^ 128) KW fAlN) +
            word (2 ^ 128) KW fBlN) <<< 28) = word (2 ^ 128) kc.validCnt (fun u => (scLN + (kc.j0Base + step0 * u) * fAlN u + fBlN u) <<< 28) :=
          hlt_eq _ _ (by rw [hve]; exact hsh_lt scLN fAlN fBlN (fun u hu => (hshort u (by omega)).2.1) (fun u hu => lt_of_le_of_lt (Nat.le_add_left ..) (hlt u (by omega)).2.2.1)) hsLN_m
        have hsHN_e : ((onesTab KPOW * scHN + kc.j0Base * word (2 ^ 128) KW fAhN + step0 * mulIdxP KPOW (word (2 ^ 128) KW fAhN) +
            word (2 ^ 128) KW fBhN) <<< 28) = word (2 ^ 128) kc.validCnt (fun u => (scHN + (kc.j0Base + step0 * u) * fAhN u + fBhN u) <<< 28) :=
          hlt_eq _ _ (by rw [hve]; exact hsh_lt scHN fAhN fBhN (fun u hu => (hshort u (by omega)).2.2.2.2.2.1) (fun u hu => lt_of_le_of_lt (Nat.le_add_left ..) (hlt u (by omega)).2.2.2.2.2)) hsHN_m
        have hX_e : kc.X = word (2 ^ 128) kc.validCnt fX := by rw [hX, hve]
        have hxl_e : (512 * kc.j0Base + 255 - LDEN) * kc.X + 512 * step0 * kc.mulX =
            word (2 ^ 128) kc.validCnt (fun u => (512 * (kc.j0Base + step0 * u) + 255 - LDEN) * fX u) := by
          rw [hX, hmulX, hve, word_mul_left, word_mul_left, word_add]
          exact word_congr fun u hu => hxl_id u (hve ▸ hu)
        have hlLo_e : ((S0Lo sp * kc.Xnext) <<< 28) + ((onesTab KPOW * scLN + kc.j0Base * word (2 ^ 128) KW fAlN +
            step0 * mulIdxP KPOW (word (2 ^ 128) KW fAlN) + word (2 ^ 128) KW fBlN) <<< 28) =
            word (2 ^ 128) kc.validCnt (fun u => ((S0Lo sp * fXn u) <<< 28) + ((scLN + (kc.j0Base + step0 * u) * fAlN u + fBlN u) <<< 28)) := by
          rw [hsLN_e, hXn, hve, word_mul_left, word128_shiftLeft, word_add]
        have hrHi_e : ((S0_0 / sp.phi * kc.Xprev) <<< 28) + ((onesTab KPOW * scHN + kc.j0Base * word (2 ^ 128) KW fAhN +
            step0 * mulIdxP KPOW (word (2 ^ 128) KW fAhN) + word (2 ^ 128) KW fBhN) <<< 28) =
            word (2 ^ 128) kc.validCnt (fun u => ((S0_0 / sp.phi * fXp u) <<< 28) + ((scHN + (kc.j0Base + step0 * u) * fAhN u + fBhN u) <<< 28)) := by
          rw [hsHN_e, hXp, hve, word_mul_left, word128_shiftLeft, word_add]
        rw [hxl_e, hX_e, hlLo_e, hsLP_e, hsHP_e, hrHi_e] at h1; exact h1
      · simp only [hmod_and] at h2
        rw [hxl_m, hX_m, hlLo_m, hsLP_m, hsHP_m, hrHi_m] at h2; exact h2
    exact checkJumpLoop_sound hsv KW kc.validCnt 0 kc.j0Base dCur cur cur' rem rem'
      fX fXp fXn fAlP fAlN fBlP fBlN fAhP fAhN fBhP fBhN hv
      (fun u hu => hX40 u (by omega)) (fun u hu => hX_id u (by omega))
      (fun u hu => hchain u (by omega)) hmono hj15 hjlo hjtv hdle hshort hrun_norm


abbrev coc_dCU (sp : ModSpec) (c ch k u : ℕ) : ℕ :=
  ∑ v ∈ range (sp.st0 >>> shOf sp k),
    gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))

abbrev coc_dWU (sp : ModSpec) (c ch k u : ℕ) : ℕ :=
  ∑ v ∈ range (sp.st0 >>> shOf sp k),
    ((sp.st0 >>> shOf sp k) - 1 - v) * gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))

abbrev coc_dCL (sp : ModSpec) (c ch k u : ℕ) : ℕ :=
  ∑ v ∈ range (sp.st0 >>> shOf sp k),
    gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))

abbrev coc_dWL (sp : ModSpec) (c ch k u : ℕ) : ℕ :=
  ∑ v ∈ range (sp.st0 >>> shOf sp k),
    ((sp.st0 >>> shOf sp k) - 1 - v) * gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + ((sp.st0 >>> shOf sp k) * u + v))


abbrev coc_gOL (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_ck 3 * coc_dCL sp c ch 3 u + coc_ck 5 * coc_dCL sp c ch 5 u + coc_ck 7 * coc_dCL sp c ch 7 u

abbrev coc_gEU (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_ck 2 * coc_dCU sp c ch 2 u + coc_ck 4 * coc_dCU sp c ch 4 u + coc_ck 6 * coc_dCU sp c ch 6 u

abbrev coc_gOU (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_ck 3 * coc_dCU sp c ch 3 u + coc_ck 5 * coc_dCU sp c ch 5 u + coc_ck 7 * coc_dCU sp c ch 7 u

abbrev coc_gEL (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_ck 2 * coc_dCL sp c ch 2 u + coc_ck 4 * coc_dCL sp c ch 4 u + coc_ck 6 * coc_dCL sp c ch 6 u

abbrev coc_gqLP (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_pk sp 2 * coc_ck 2 * coc_dWU sp c ch 2 u + coc_pk sp 4 * coc_ck 4 * coc_dWU sp c ch 4 u + coc_pk sp 6 * coc_ck 6 * coc_dWU sp c ch 6 u


abbrev coc_gqLN (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_pk sp 3 * (1260 * 4097 * coc_dCL sp c ch 3 u + coc_ck 3 * coc_dWL sp c ch 3 u) +
  coc_pk sp 5 * (1260 * 4097 * coc_dCL sp c ch 5 u + coc_ck 5 * coc_dWL sp c ch 5 u) +
  coc_pk sp 7 * (1260 * 4097 * coc_dCL sp c ch 7 u + coc_ck 7 * coc_dWL sp c ch 7 u) +
  coc_pk sp 2 * (1260 * 4096) * coc_dCU sp c ch 2 u + coc_pk sp 4 * (1260 * 4096) * coc_dCU sp c ch 4 u + coc_pk sp 6 * (1260 * 4096) * coc_dCU sp c ch 6 u

abbrev coc_gqHP (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_pk sp 3 * (1260 * 4096) * coc_dCU sp c ch 3 u + coc_pk sp 5 * (1260 * 4096) * coc_dCU sp c ch 5 u + coc_pk sp 7 * (1260 * 4096) * coc_dCU sp c ch 7 u +
  coc_pk sp 2 * (1260 * 4097 * coc_dCL sp c ch 2 u + coc_ck 2 * coc_dWL sp c ch 2 u) +
  coc_pk sp 4 * (1260 * 4097 * coc_dCL sp c ch 4 u + coc_ck 4 * coc_dWL sp c ch 4 u) +
  coc_pk sp 6 * (1260 * 4097 * coc_dCL sp c ch 6 u + coc_ck 6 * coc_dWL sp c ch 6 u)


abbrev coc_gqHN (sp : ModSpec) (c ch u : ℕ) : ℕ :=
  coc_pk sp 3 * coc_ck 3 * coc_dWU sp c ch 3 u + coc_pk sp 5 * coc_ck 5 * coc_dWU sp c ch 5 u + coc_pk sp 7 * coc_ck 7 * coc_dWU sp c ch 7 u

abbrev coc_fAlP (sp : ModSpec) (c ch u : ℕ) : ℕ := total (coc_gOL sp c ch) (u + 1)

abbrev coc_fAlN (sp : ModSpec) (c ch u : ℕ) : ℕ := total (coc_gEU sp c ch) (u + 1)

abbrev coc_fAhP (sp : ModSpec) (c ch u : ℕ) : ℕ := total (coc_gOU sp c ch) (u + 1)

abbrev coc_fAhN (sp : ModSpec) (c ch u : ℕ) : ℕ := total (coc_gEL sp c ch) (u + 1)

abbrev coc_fBlP (sp : ModSpec) (c ch u : ℕ) : ℕ := sp.st0 * (∑ v ∈ range u, total (coc_gEU sp c ch) (v + 1)) + total (coc_gqLP sp c ch) (u + 1)

abbrev coc_fBlN (sp : ModSpec) (c ch u : ℕ) : ℕ := sp.st0 * (∑ v ∈ range u, total (coc_gOL sp c ch) (v + 1)) + total (coc_gqLN sp c ch) (u + 1)

abbrev coc_fBhP (sp : ModSpec) (c ch u : ℕ) : ℕ := sp.st0 * (∑ v ∈ range u, total (coc_gEL sp c ch) (v + 1)) + total (coc_gqHP sp c ch) (u + 1)


abbrev coc_fBhN (sp : ModSpec) (c ch u : ℕ) : ℕ := sp.st0 * (∑ v ∈ range u, total (coc_gOU sp c ch) (v + 1)) + total (coc_gqHN sp c ch) (u + 1)


theorem coc_stepK {sp : ModSpec} (hst_le8 : ∀ k, 2 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8)
    (hst_vals : ∀ k, 2 ≤ k → k ≤ 7 →
      let sh := shOf sp k; let st := sp.st0 >>> sh
      (st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8) ∧ (1 <<< sh) * st = sp.st0 ∧ 16 ≤ jloQ sh ∧ k ≤ st * KW)
    {c ch : ℕ} (hch_lt : ch < nChunkW sp.st0)
    (k w pkPrev : ℕ) (ls : LevelSum)
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hw1 : 16 ≤ w) (hw2 : w ≤ 20)
    (hcl : ls.chunks.length = nChunkW sp.st0)
    (hcg : ls.chunks.getD ch 0 = word (2 ^ w) ((sp.st0 >>> shOf sp k) * KW)
      (fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t)))
    (hpk : pkPrev = word (2 ^ w) k
      (fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t)))
    (hgbd : ∀ i, gTruncK sp c k i < 2 ^ w) :
    let lm := mkLevelMasks sp.st0 k (shOf sp k) w
    let st := sp.st0 >>> shOf sp k
    let rawU := (ls.chunks.drop ch).headD 0
    let sd := stepDelta lm pkPrev rawU
    let aU := fun t => gTruncK sp c k (jloQ (shOf sp k) - st + 1 + st * KW * ch + t)
    let aL := fun t => gTruncK sp c k (jloQ (shOf sp k) - st + 1 - k + st * KW * ch + t)
    sd.2.2 = word (2 ^ w) k (fun t => gTruncK sp c k (jloQ (shOf sp k) - st + 1 - k + st * KW * (ch + 1) + t)) ∧
    sd.1.1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, aU (st * u + v)) ∧
    sd.1.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * aU (st * u + v)) ∧
    sd.2.1.1 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, aL (st * u + v)) ∧
    sd.2.1.2 = word (2 ^ 128) KW (fun u => ∑ v ∈ range st, (st - 1 - v) * aL (st * u + v)) ∧
    (∀ u < KW, (∑ v ∈ range st, aU (st * u + v)) < 8 * 2 ^ 20) ∧
    (∀ u < KW, (∑ v ∈ range st, (st - 1 - v) * aU (st * u + v)) < 28 * 2 ^ 20) ∧
    (∀ u < KW, (∑ v ∈ range st, aL (st * u + v)) < 8 * 2 ^ 20) ∧
    (∀ u < KW, (∑ v ∈ range st, (st - 1 - v) * aL (st * u + v)) < 28 * 2 ^ 20) := by
  have hv := hst_vals k hk2 hk7
  have hhd : (ls.chunks.drop ch).headD 0 = ls.chunks.getD ch 0 := by
    rw [List.drop_eq_getElem_cons (hcl.symm ▸ hch_lt), List.getD_eq_getElem _ _ (hcl.symm ▸ hch_lt)]; rfl
  dsimp only
  rw [hhd, hcg, hpk, stepDelta_eq hk2 hk7 hw1 hw2 hv.1 _ _ (fun t _ => hgbd _) (fun t _ => hgbd _)]
  dsimp only
  have hd := delayChunk_spec (st0 := sp.st0) (k := k) (sh := shOf sp k) (w := w) hv.2.2.2
    (fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t))
    (fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t))
    (fun t _ => hgbd _) (fun t _ => hgbd _)
  have hst8 := hst_le8 k hk2 hk7
  have h16 := hv.2.2.1
  have hdl_eq : (delayChunk (mkLevelMasks sp.st0 k (shOf sp k) w)
      (word (2 ^ w) k fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t))
      (word (2 ^ w) ((sp.st0 >>> shOf sp k) * KW) fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t))).1 =
      word (2 ^ w) ((sp.st0 >>> shOf sp k) * KW)
        (fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t)) := by
    rw [hd.1]; exact word_congr fun t _ => by
      split_ifs with ht
      · rfl
      · exact congrArg (gTruncK sp c k) (by omega)
  have hfu := foldDelta_spec (st0 := sp.st0) (k := k) (sh := shOf sp k) hw1 hw2 hv.1
    (fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch + t))
    (fun t _ => hgbd _)
  have hfl := foldDelta_spec (st0 := sp.st0) (k := k) (sh := shOf sp k) hw1 hw2 hv.1
    (fun t => gTruncK sp c k (jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch + t))
    (fun t _ => hgbd _)
  rw [hdl_eq]
  have h2w : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw2
  refine ⟨?_, hfu.1, hfu.2.1, hfl.1, hfl.2.1,
    fun u hu => (hfu.2.2.1 u hu).trans_le (Nat.mul_le_mul hst8 h2w),
    fun u hu => (hfu.2.2.2 u hu).trans_le (Nat.mul_le_mul_left 28 h2w),
    fun u hu => (hfl.2.2.1 u hu).trans_le (Nat.mul_le_mul hst8 h2w),
    fun u hu => (hfl.2.2.2 u hu).trans_le (Nat.mul_le_mul_left 28 h2w)⟩
  rw [hd.2]; exact word_congr fun t _ => congrArg (gTruncK sp c k) (by
    have hmul : (sp.st0 >>> shOf sp k) * KW * (ch + 1) = (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * KW := by ring
    have hkl := hv.2.2.2; omega)


theorem coc_step_alg {sp : ModSpec}
    (hst_le8 : ∀ k, 2 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8)
    (hst_vals : ∀ k, 2 ≤ k → k ≤ 7 →
      let sh := shOf sp k; let st := sp.st0 >>> sh
      (st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8) ∧ (1 <<< sh) * st = sp.st0 ∧ 16 ≤ jloQ sh ∧ k ≤ st * KW)
    (hjlo_mul : ∀ k, 1 ≤ k → k ≤ 7 → (1 <<< shOf sp k) * jloQ (shOf sp k) = jlo0Const)
    {c ch scLP scLN scHP scHN : ℕ} {b1Lo b1Hi : ℝ}
    (hInvL : (scLP : ℝ) - (scLN : ℝ) = b1Lo - baseHiK sp c 2 ch + baseLoK sp c 3 ch - baseHiK sp c 4 ch +
      baseLoK sp c 5 ch - baseHiK sp c 6 ch + baseLoK sp c 7 ch)
    (hInvH : (scHP : ℝ) - (scHN : ℝ) = b1Hi - baseLoK sp c 2 ch + baseHiK sp c 3 ch - baseLoK sp c 4 ch +
      baseHiK sp c 5 ch - baseLoK sp c 6 ch + baseHiK sp c 7 ch)
    (u : ℕ) :
    let j0u := jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u
    let mU := fun k => jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch
    let mL := fun k => mU k - k
    let loAt := fun k => ((coc_pk sp k : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range (mL k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncK sp c k i : ℕ) : ℝ) -
      1260 * ((∑ i ∈ range (mL k + (sp.st0 >>> shOf sp k) * u + 1), gTruncK sp c k i : ℕ) : ℝ)))
    let hiAt := fun k => ((coc_pk sp k : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range (mU k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncK sp c k i : ℕ) : ℝ) +
      (1260 * 4096 : ℝ) * ((∑ i ∈ range (mU k + (sp.st0 >>> shOf sp k) * u + 1), gTruncK sp c k i : ℕ) : ℝ)))
    ((scLP + j0u * coc_fAlP sp c ch u + coc_fBlP sp c ch u : ℕ) : ℝ) - ((scLN + j0u * coc_fAlN sp c ch u + coc_fBlN sp c ch u : ℕ) : ℝ) =
      b1Lo - hiAt 2 + loAt 3 - hiAt 4 + loAt 5 - hiAt 6 + loAt 7 ∧
    ((scHP + j0u * coc_fAhP sp c ch u + coc_fBhP sp c ch u : ℕ) : ℝ) - ((scHN + j0u * coc_fAhN sp c ch u + coc_fBhN sp c ch u : ℕ) : ℝ) =
      b1Hi - loAt 2 + hiAt 3 - loAt 4 + hiAt 5 - loAt 6 + hiAt 7 := by
  intro j0u mU mL loAt hiAt
  have hL_k : ∀ k, 2 ≤ k → k ≤ 7 →
      loAt k = baseLoK sp c k ch +
        (j0u : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range (u + 1), coc_dCL sp c ch k i : ℕ) : ℝ)) -
        (sp.st0 : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range u, ∑ r ∈ range (i + 1), coc_dCL sp c ch k r : ℕ) : ℝ)) -
        (coc_pk sp k : ℝ) * ((1260 * 4097 : ℝ) * ((∑ i ∈ range (u + 1), coc_dCL sp c ch k i : ℕ) : ℝ) +
          (coc_ck k : ℝ) * ((∑ i ∈ range (u + 1), coc_dWL sp c ch k i : ℕ) : ℝ)) := fun k hk2 hk7 => by
    have hv := hst_vals k hk2 hk7
    have hst8 := hst_le8 k hk2 hk7
    have hck_k : coc_ck k * k = 1260 * 4096 := by dsimp [coc_ck]; interval_cases k <;> decide
    have hm_ge : sp.st0 >>> shOf sp k - 1 ≤ mL k := by dsimp [mL, mU]; omega
    have hcut : mL k - (sp.st0 >>> shOf sp k - 1) =
        jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * ch := by
      have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by rcases hv.1 with h | h | h | h <;> omega
      dsimp [mL, mU]; omega
    have hj0_k : coc_pk sp k * (mL k + k) + sp.st0 * u = j0u := by
      have hmk : mL k + k = mU k := by dsimp [mL, mU]; omega
      rw [hmk]; dsimp [mU, j0u, coc_pk]
      rw [mul_add, hjlo_mul k (by omega) hk7]
      have : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * KW * ch) = sp.st0 * (KW * ch) := by
        calc _ = ((1 <<< shOf sp k) * (sp.st0 >>> shOf sp k)) * (KW * ch) := by ring
          _ = sp.st0 * (KW * ch) := by rw [hv.2.1]
      omega
    have h := level_L_step_real (pk := coc_pk sp k) (ck := coc_ck k) (st0 := sp.st0) (st := sp.st0 >>> shOf sp k)
      (m0 := mL k) (by rcases hv.1 with h | h | h | h <;> omega) hm_ge hv.2.1 k hck_k (gTruncK sp c k) u
    dsimp only at h; rw [hcut, hj0_k] at h; exact h
  have hU_k : ∀ k, 2 ≤ k → k ≤ 7 →
      hiAt k = baseHiK sp c k ch +
        (j0u : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range (u + 1), coc_dCU sp c ch k i : ℕ) : ℝ)) -
        (sp.st0 : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range u, ∑ r ∈ range (i + 1), coc_dCU sp c ch k r : ℕ) : ℝ)) +
        (coc_pk sp k : ℝ) * (1260 * 4096 : ℝ) * ((∑ i ∈ range (u + 1), coc_dCU sp c ch k i : ℕ) : ℝ) -
        (coc_pk sp k : ℝ) * (coc_ck k : ℝ) * ((∑ i ∈ range (u + 1), coc_dWU sp c ch k i : ℕ) : ℝ) := fun k hk2 hk7 => by
    have hv := hst_vals k hk2 hk7
    have hst8 := hst_le8 k hk2 hk7
    have hm_ge : sp.st0 >>> shOf sp k - 1 ≤ mU k := by dsimp [mU]; omega
    have hcut : mU k - (sp.st0 >>> shOf sp k - 1) =
        jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * ch := by
      have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by rcases hv.1 with h | h | h | h <;> omega
      dsimp [mU]; omega
    have hj0_k : coc_pk sp k * mU k + sp.st0 * u = j0u := by
      dsimp [mU, j0u, coc_pk]
      rw [mul_add, hjlo_mul k (by omega) hk7]
      have : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * KW * ch) = sp.st0 * (KW * ch) := by
        calc _ = ((1 <<< shOf sp k) * (sp.st0 >>> shOf sp k)) * (KW * ch) := by ring
          _ = sp.st0 * (KW * ch) := by rw [hv.2.1]
      omega
    have h := level_U_step_real (pk := coc_pk sp k) (ck := coc_ck k) (st0 := sp.st0) (st := sp.st0 >>> shOf sp k)
      (m0 := mU k) (by rcases hv.1 with h | h | h | h <;> omega) hm_ge hv.2.1 (gTruncK sp c k) u
    dsimp only at h; rw [hcut, hj0_k] at h; exact h
  have hP1_lin : ∀ (a b c_ : ℕ → ℕ) (ca cb cc n : ℕ),
      total (fun i => ca * a i + cb * b i + cc * c_ i) n =
        ca * total a n + cb * total b n + cc * total c_ n := fun a b c_ ca cb cc n => by
    unfold total; simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hP2_lin : ∀ (a b c_ : ℕ → ℕ) (ca cb cc n : ℕ),
      (∑ v ∈ range n, total (fun i => ca * a i + cb * b i + cc * c_ i) (v + 1)) =
        ca * (∑ v ∈ range n, total a (v + 1)) + cb * (∑ v ∈ range n, total b (v + 1)) +
        cc * (∑ v ∈ range n, total c_ (v + 1)) := fun a b c_ ca cb cc n => by
    simp only [hP1_lin, Finset.sum_add_distrib, Finset.mul_sum]
  have eOL1 := hP1_lin (coc_dCL sp c ch 3) (coc_dCL sp c ch 5) (coc_dCL sp c ch 7) (coc_ck 3) (coc_ck 5) (coc_ck 7) (u + 1)
  have eEU1 := hP1_lin (coc_dCU sp c ch 2) (coc_dCU sp c ch 4) (coc_dCU sp c ch 6) (coc_ck 2) (coc_ck 4) (coc_ck 6) (u + 1)
  have eOU1 := hP1_lin (coc_dCU sp c ch 3) (coc_dCU sp c ch 5) (coc_dCU sp c ch 7) (coc_ck 3) (coc_ck 5) (coc_ck 7) (u + 1)
  have eEL1 := hP1_lin (coc_dCL sp c ch 2) (coc_dCL sp c ch 4) (coc_dCL sp c ch 6) (coc_ck 2) (coc_ck 4) (coc_ck 6) (u + 1)
  have eOL2 := hP2_lin (coc_dCL sp c ch 3) (coc_dCL sp c ch 5) (coc_dCL sp c ch 7) (coc_ck 3) (coc_ck 5) (coc_ck 7) u
  have eEU2 := hP2_lin (coc_dCU sp c ch 2) (coc_dCU sp c ch 4) (coc_dCU sp c ch 6) (coc_ck 2) (coc_ck 4) (coc_ck 6) u
  have eOU2 := hP2_lin (coc_dCU sp c ch 3) (coc_dCU sp c ch 5) (coc_dCU sp c ch 7) (coc_ck 3) (coc_ck 5) (coc_ck 7) u
  have eEL2 := hP2_lin (coc_dCL sp c ch 2) (coc_dCL sp c ch 4) (coc_dCL sp c ch 6) (coc_ck 2) (coc_ck 4) (coc_ck 6) u
  have eqLP : total (coc_gqLP sp c ch) (u + 1) = coc_pk sp 2 * coc_ck 2 * total (coc_dWU sp c ch 2) (u + 1) +
      coc_pk sp 4 * coc_ck 4 * total (coc_dWU sp c ch 4) (u + 1) + coc_pk sp 6 * coc_ck 6 * total (coc_dWU sp c ch 6) (u + 1) := by
    unfold total coc_gqLP; simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have eqHN : total (coc_gqHN sp c ch) (u + 1) = coc_pk sp 3 * coc_ck 3 * total (coc_dWU sp c ch 3) (u + 1) +
      coc_pk sp 5 * coc_ck 5 * total (coc_dWU sp c ch 5) (u + 1) + coc_pk sp 7 * coc_ck 7 * total (coc_dWU sp c ch 7) (u + 1) := by
    unfold total coc_gqHN; simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have eqLN : total (coc_gqLN sp c ch) (u + 1) =
      coc_pk sp 3 * (1260 * 4097 * total (coc_dCL sp c ch 3) (u + 1) + coc_ck 3 * total (coc_dWL sp c ch 3) (u + 1)) +
      coc_pk sp 5 * (1260 * 4097 * total (coc_dCL sp c ch 5) (u + 1) + coc_ck 5 * total (coc_dWL sp c ch 5) (u + 1)) +
      coc_pk sp 7 * (1260 * 4097 * total (coc_dCL sp c ch 7) (u + 1) + coc_ck 7 * total (coc_dWL sp c ch 7) (u + 1)) +
      coc_pk sp 2 * (1260 * 4096) * total (coc_dCU sp c ch 2) (u + 1) +
      coc_pk sp 4 * (1260 * 4096) * total (coc_dCU sp c ch 4) (u + 1) +
      coc_pk sp 6 * (1260 * 4096) * total (coc_dCU sp c ch 6) (u + 1) := by
    unfold total coc_gqLN; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have eqHP : total (coc_gqHP sp c ch) (u + 1) =
      coc_pk sp 3 * (1260 * 4096) * total (coc_dCU sp c ch 3) (u + 1) +
      coc_pk sp 5 * (1260 * 4096) * total (coc_dCU sp c ch 5) (u + 1) +
      coc_pk sp 7 * (1260 * 4096) * total (coc_dCU sp c ch 7) (u + 1) +
      coc_pk sp 2 * (1260 * 4097 * total (coc_dCL sp c ch 2) (u + 1) + coc_ck 2 * total (coc_dWL sp c ch 2) (u + 1)) +
      coc_pk sp 4 * (1260 * 4097 * total (coc_dCL sp c ch 4) (u + 1) + coc_ck 4 * total (coc_dWL sp c ch 4) (u + 1)) +
      coc_pk sp 6 * (1260 * 4097 * total (coc_dCL sp c ch 6) (u + 1) + coc_ck 6 * total (coc_dWL sp c ch 6) (u + 1)) := by
    unfold total coc_gqHP; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  constructor
  · rw [hU_k 2 (by decide) (by decide), hL_k 3 (by decide) (by decide),
        hU_k 4 (by decide) (by decide), hL_k 5 (by decide) (by decide),
        hU_k 6 (by decide) (by decide), hL_k 7 (by decide) (by decide)]
    dsimp only [coc_fAlP, coc_fAlN, coc_fBlP, coc_fBlN, coc_gOL, coc_gEU]
    rw [eOL1, eEU1, eOL2, eEU2, eqLP, eqLN]; unfold total
    push_cast; linarith only [hInvL]
  · rw [hL_k 2 (by decide) (by decide), hU_k 3 (by decide) (by decide),
        hL_k 4 (by decide) (by decide), hU_k 5 (by decide) (by decide),
        hL_k 6 (by decide) (by decide), hU_k 7 (by decide) (by decide)]
    dsimp only [coc_fAhP, coc_fAhN, coc_fBhP, coc_fBhN, coc_gOU, coc_gEL]
    rw [eOU1, eEL1, eOU2, eEL2, eqHP, eqHN]; unfold total
    push_cast; linarith only [hInvH]


theorem coc_short_u {sp : ModSpec} (hsv : SpecValid sp)
    (hst_vals : ∀ k, 2 ≤ k → k ≤ 7 →
      let sh := shOf sp k; let st := sp.st0 >>> sh
      (st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8) ∧ (1 <<< sh) * st = sp.st0 ∧ 16 ≤ jloQ sh ∧ k ≤ st * KW)
    (hjlo_mul : ∀ k, 1 ≤ k → k ≤ 7 → (1 <<< shOf sp k) * jloQ (shOf sp k) = jlo0Const)
    {c ch scLP scLN scHP scHN : ℕ} {s1 : LevelSum} {kc : KnotChunk}
    (hs1 : ∀ m, jloQ (shOf sp 1) - 1 ≤ m →
      (∑ i ∈ range (m + 1), cntK sp c 1 i) = s1.cbL ∧
      (∑ i ∈ range (m + 1), i * cntK sp c 1 i) = s1.w0L)
    (hscLP_lt : scLP < 2 ^ 94) (hscLN_lt : scLN < 2 ^ 94) (hscHP_lt : scHP < 2 ^ 94) (hscHN_lt : scHN < 2 ^ 94)
    (hvc_eq : kc.validCnt = min (nKnotsOf sp.st0 - KW * ch) KW)
    (hj0_eq : kc.j0Base = jlo0Const + sp.st0 * (KW * ch))
    (hj_le_jhi : ∀ u < kc.validCnt, jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u ≤ jhi0Const)
    (hSbd_tight : ∀ u < KW,
      coc_fAlP sp c ch u < 2 ^ 66 ∧ coc_fAlN sp c ch u < 2 ^ 66 ∧ coc_fBlP sp c ch u < 2 ^ 88 ∧ coc_fBlN sp c ch u < 2 ^ 88 ∧
      coc_fAhP sp c ch u < 2 ^ 66 ∧ coc_fAhN sp c ch u < 2 ^ 66 ∧ coc_fBhP sp c ch u < 2 ^ 88 ∧ coc_fBhN sp c ch u < 2 ^ 88)
    (hstep_alg : ∀ u, u < KW →
      let j0u := jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u
      let mU := fun k => jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch
      let mL := fun k => mU k - k
      let loAt := fun k => ((coc_pk sp k : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range (mL k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncK sp c k i : ℕ) : ℝ) -
        1260 * ((∑ i ∈ range (mL k + (sp.st0 >>> shOf sp k) * u + 1), gTruncK sp c k i : ℕ) : ℝ)))
      let hiAt := fun k => ((coc_pk sp k : ℝ) * ((coc_ck k : ℝ) * ((∑ i ∈ range (mU k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncK sp c k i : ℕ) : ℝ) +
        (1260 * 4096 : ℝ) * ((∑ i ∈ range (mU k + (sp.st0 >>> shOf sp k) * u + 1), gTruncK sp c k i : ℕ) : ℝ)))
      let b1Lo : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) - 1260 * (s1.cbL : ℝ))
      let b1Hi : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) + (1260 * 4096 : ℝ) * (s1.cbL : ℝ))
      ((scLP + j0u * coc_fAlP sp c ch u + coc_fBlP sp c ch u : ℕ) : ℝ) - ((scLN + j0u * coc_fAlN sp c ch u + coc_fBlN sp c ch u : ℕ) : ℝ) =
        b1Lo - hiAt 2 + loAt 3 - hiAt 4 + loAt 5 - hiAt 6 + loAt 7 ∧
      ((scHP + j0u * coc_fAhP sp c ch u + coc_fBhP sp c ch u : ℕ) : ℝ) - ((scHN + j0u * coc_fAhN sp c ch u + coc_fBhN sp c ch u : ℕ) : ℝ) =
        b1Hi - loAt 2 + hiAt 3 - loAt 4 + hiAt 5 - loAt 6 + hiAt 7)
    (u : ℕ) (hu : u < kc.validCnt) :
    ShortAt0 sp c (kc.j0Base + sp.st0 * u)
      (coc_fAlP sp c ch u) (coc_fAlN sp c ch u) (coc_fBlP sp c ch u) (coc_fBlN sp c ch u)
      (coc_fAhP sp c ch u) (coc_fAhN sp c ch u) (coc_fBhP sp c ch u) (coc_fBhN sp c ch u)
      scLP scLN scHP scHN := by
  have huW : u < KW := by rw [hvc_eq] at hu; exact lt_of_lt_of_le hu (min_le_right ..)
  have hbt := hSbd_tight u huW
  refine ⟨hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbt.2.2.2.2.1, hbt.2.2.2.2.2.1,
    hbt.2.2.2.2.2.2.1, hbt.2.2.2.2.2.2.2, hscLP_lt, hscLN_lt, hscHP_lt, hscHN_lt, ?_⟩
  intro V hV hj15 hx7 hxM
  rw [hj0_eq] at hj15 hx7 hxM ⊢
  set j0u := jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u
  let b1Lo : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) - 1260 * (s1.cbL : ℝ))
  let b1Hi : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) + (1260 * 4096 : ℝ) * (s1.cbL : ℝ))
  have hj0_dvd : ∀ k, 1 ≤ k → k ≤ 7 → 2 ^ shOf sp k ∣ j0u := fun k hk1 hk7 => by
    have hsh := (sv_sh_ok hsv hk1 hk7).2.1
    have hd_st := (sv_sh_ok hsv hk1 hk7).2.2
    have hd_jlo : 2 ^ shOf sp k ∣ jlo0Const := by
      unfold jlo0Const; interval_cases (shOf sp k) <;> decide
    exact dvd_add (dvd_add hd_jlo (dvd_mul_of_dvd_left hd_st _)) (dvd_mul_of_dvd_left hd_st _)
  have hju_eq : ∀ k, 2 ≤ k → k ≤ 7 →
      j0u / 2 ^ shOf sp k = jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u := fun k hk2 hk7 => by
    have hv := hst_vals k hk2 hk7
    have hmul : (1 <<< shOf sp k) * (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u) = j0u := by
      rw [mul_add, mul_add, hjlo_mul k (by omega) hk7]
      have h1 : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * KW * ch) = sp.st0 * (KW * ch) := by
        calc _ = ((1 <<< shOf sp k) * (sp.st0 >>> shOf sp k)) * (KW * ch) := by ring
          _ = sp.st0 * (KW * ch) := by rw [hv.2.1]
      have h2 : (1 <<< shOf sp k) * ((sp.st0 >>> shOf sp k) * u) = sp.st0 * u := by
        rw [← mul_assoc, hv.2.1]
      rw [h1, h2]
    rw [Nat.one_shiftLeft] at hmul
    rw [← hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hju_le : ∀ k, 2 ≤ k → k ≤ 7 → j0u / 2 ^ shOf sp k ≤ jhiQ (shOf sp k) := fun k _ _ => by
    unfold jhiQ; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (hj_le_jhi u hu)
  have htrunc_eq : ∀ k m, m ≤ jhiQ (shOf sp k) →
      (∑ i ∈ range (m + 1), gTruncK sp c k i) = (∑ i ∈ range (m + 1), cntK sp c k i) ∧
      (∑ i ∈ range (m + 1), i * gTruncK sp c k i) = (∑ i ∈ range (m + 1), i * cntK sp c k i) := fun k m hm => by
    constructor
    · exact Finset.sum_congr rfl fun i hi => by dsimp [gTruncK]; rw [ite_eq_left (by have := mem_range.mp hi; omega)]
    · exact Finset.sum_congr rfl fun i hi => by dsimp [gTruncK]; rw [ite_eq_left (by have := mem_range.mp hi; omega)]
  have hb1 := level_real_bound hsv (c := c) (k := 1) (by decide) (by decide) hj15 (by omega) (hj0_dvd 1 (by decide) (by decide)) hx7
  have hb2 := level_real_bound hsv (c := c) (k := 2) (by decide) (by decide) hj15 (by omega) (hj0_dvd 2 (by decide) (by decide)) hx7
  have hb3 := level_real_bound hsv (c := c) (k := 3) (by decide) (by decide) hj15 (by omega) (hj0_dvd 3 (by decide) (by decide)) hx7
  have hb4 := level_real_bound hsv (c := c) (k := 4) (by decide) (by decide) hj15 (by omega) (hj0_dvd 4 (by decide) (by decide)) hx7
  have hb5 := level_real_bound hsv (c := c) (k := 5) (by decide) (by decide) hj15 (by omega) (hj0_dvd 5 (by decide) (by decide)) hx7
  have hb6 := level_real_bound hsv (c := c) (k := 6) (by decide) (by decide) hj15 (by omega) (hj0_dvd 6 (by decide) (by decide)) hx7
  have hb7 := level_real_bound hsv (c := c) (k := 7) (by decide) (by decide) hj15 (by omega) (hj0_dvd 7 (by decide) (by decide)) hx7
  have hj1_ge : jloQ (shOf sp 1) ≤ j0u / 2 ^ shOf sp 1 := by
    unfold jloQ; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (by omega)
  have h1u := hs1 (j0u / 2 ^ shOf sp 1) (by omega)
  have h1l := hs1 (j0u / 2 ^ shOf sp 1 - 1) (by omega)
  have hconvL : ∀ k, 2 ≤ k → k ≤ 7 →
      (∑ i ∈ range (j0u / 2 ^ shOf sp k - k + 1), cntK sp c k i) =
        (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * u + 1), gTruncK sp c k i) ∧
      (∑ i ∈ range (j0u / 2 ^ shOf sp k - k + 1), i * cntK sp c k i) =
        (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncK sp c k i) := fun k hk2 hk7 => by
    have hv := hst_vals k hk2 hk7
    have heq : j0u / 2 ^ shOf sp k - k = jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * u := by
      rw [hju_eq k hk2 hk7]; have := hv.2.2.1; omega
    rw [← heq]
    have ht := htrunc_eq k (j0u / 2 ^ shOf sp k - k) (le_trans (Nat.sub_le ..) (hju_le k hk2 hk7))
    exact ⟨ht.1.symm, ht.2.symm⟩
  have hconvU : ∀ k, 2 ≤ k → k ≤ 7 →
      (∑ i ∈ range (j0u / 2 ^ shOf sp k + 1), cntK sp c k i) =
        (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u + 1), gTruncK sp c k i) ∧
      (∑ i ∈ range (j0u / 2 ^ shOf sp k + 1), i * cntK sp c k i) =
        (∑ i ∈ range (jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * u + 1), i * gTruncK sp c k i) := fun k hk2 hk7 => by
    rw [← hju_eq k hk2 hk7]
    have ht := htrunc_eq k (j0u / 2 ^ shOf sp k) (hju_le k hk2 hk7)
    exact ⟨ht.1.symm, ht.2.symm⟩
  have hS_exp : (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c),
        (F260.D (shortFactors (rough W9 ζ) BCUT) * V) n) =
      (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) -
      (1 / 2) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 2) n) +
      (1 / 3) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 3) n) -
      (1 / 4) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 4) n) +
      (1 / 5) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 5) n) -
      (1 / 6) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 6) n) +
      (1 / 7) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 7) n) := by
    have hpt : ∀ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c),
        (F260.D (shortFactors (rough W9 ζ) BCUT) * V) n =
          ∑ m ∈ range 7, (-1 : ℝ) ^ m / ((m : ℝ) + 1) * Real.log n * (atoms BCUT ^ (m + 1)) n := fun n hn => by
      simp only [residueRange, mem_filter, mem_range] at hn
      exact short_expansion BCUT (by decide) V hV n (by omega)
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hpull : ∀ (coef : ℝ) (k : ℕ),
        (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), coef * Real.log n * (atoms BCUT ^ k) n) =
          coef * ∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ k) n := fun coef k => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    norm_num; simp only [hpull]; ring
  dsimp only at hb1 hb2 hb3 hb4 hb5 hb6 hb7
  change _ ≤ (S0_0 : ℝ) * (1 / 1 * _) ∧ (S0_0 : ℝ) * (1 / 1 * _) ≤ _ at hb1
  rw [show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 - 1 + 1), countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.cbL from h1l.1,
      show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 - 1 + 1), i * countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.w0L from h1l.2,
      show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 + 1), countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.cbL from h1u.1,
      show (∑ i ∈ range (j0u / 2 ^ shOf sp 1 + 1), i * countQ sp.q BCUT (MicroGrid.binQ (shOf sp 1)) 1 (elemIdx sp c) i) = s1.w0L from h1u.2] at hb1
  have h2L := hconvL 2 (by decide) (by decide); have h2U := hconvU 2 (by decide) (by decide)
  have h3L := hconvL 3 (by decide) (by decide); have h3U := hconvU 3 (by decide) (by decide)
  have h4L := hconvL 4 (by decide) (by decide); have h4U := hconvU 4 (by decide) (by decide)
  have h5L := hconvL 5 (by decide) (by decide); have h5U := hconvU 5 (by decide) (by decide)
  have h6L := hconvL 6 (by decide) (by decide); have h6U := hconvU 6 (by decide) (by decide)
  have h7L := hconvL 7 (by decide) (by decide); have h7U := hconvU 7 (by decide) (by decide)
  have halg := hstep_alg u huW
  dsimp only [cntK] at h2L h2U h3L h3U h4L h4U h5L h5U h6L h6U h7L h7U
  rw [h2L.1, h2L.2, h2U.1, h2U.2] at hb2
  rw [h3L.1, h3L.2, h3U.1, h3U.2] at hb3
  rw [h4L.1, h4L.2, h4U.1, h4U.2] at hb4
  rw [h5L.1, h5L.2, h5U.1, h5U.2] at hb5
  rw [h6L.1, h6L.2, h6U.1, h6U.2] at hb6
  rw [h7L.1, h7L.2, h7U.1, h7U.2] at hb7
  have hcomb : ∀ {l1 m1 u1 l2 m2 u2 l3 m3 u3 l4 m4 u4 l5 m5 u5 l6 m6 u6 l7 m7 u7 : ℝ},
      l1 ≤ m1 ∧ m1 ≤ u1 → l2 ≤ m2 ∧ m2 ≤ u2 → l3 ≤ m3 ∧ m3 ≤ u3 →
      l4 ≤ m4 ∧ m4 ≤ u4 → l5 ≤ m5 ∧ m5 ≤ u5 → l6 ≤ m6 ∧ m6 ≤ u6 → l7 ≤ m7 ∧ m7 ≤ u7 →
      l1 - u2 + l3 - u4 + l5 - u6 + l7 ≤ m1 - m2 + m3 - m4 + m5 - m6 + m7 ∧
      m1 - m2 + m3 - m4 + m5 - m6 + m7 ≤ u1 - l2 + u3 - l4 + u5 - l6 + u7 := by
    intro l1 m1 u1 l2 m2 u2 l3 m3 u3 l4 m4 u4 l5 m5 u5 l6 m6 u6 l7 m7 u7 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by linarith only [h1.1, h2.2, h3.1, h4.2, h5.1, h6.2, h7.1],
           by linarith only [h1.2, h2.1, h3.2, h4.1, h5.2, h6.1, h7.2]⟩
  have h1eq : (1 / (1 : ℝ)) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) =
      ∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n := by norm_num
  rw [h1eq] at hb1
  have hb1' : b1Lo ≤ (S0_0 : ℝ) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) ∧
      (S0_0 : ℝ) * (∑ n ∈ residueRange (MicroGrid.node0 j0u) sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ 1) n) ≤ b1Hi := by
    simpa only [b1Lo, b1Hi, show (1260 / 1) * 4096 = 1260 * 4096 from rfl, Nat.cast_mul, Nat.cast_ofNat] using hb1
  dsimp only; rw [hS_exp]
  simp only [mul_add, mul_sub]
  rw [halg.1, halg.2]
  have hc := hcomb hb1' hb2 hb3 hb4 hb5 hb6 hb7
  simpa only [coc_pk, coc_ck, Nat.cast_ofNat] using hc


theorem kw_succ_lt_nKnots {st0 ch : ℕ}
    (hst0 : st0 = 2 ∨ st0 = 4 ∨ st0 = 8 ∨ st0 = 16 ∨ st0 = 32 ∨ st0 = 64)
    (hch1 : ch + 1 < nChunkW st0) : KW * (ch + 1) < nKnotsOf st0 := by
  unfold nChunkW at hch1; unfold nKnotsOf jhi0Const jlo0Const KW at hch1 ⊢
  rcases hst0 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem st_div_pow_vals {st0 s : ℕ}
    (hst0 : st0 = 2 ∨ st0 = 4 ∨ st0 = 8 ∨ st0 = 16 ∨ st0 = 32 ∨ st0 = 64)
    (hs : s ≤ 4) (hdvd : 2 ^ s ∣ st0) (h8 : st0 >>> s ≤ 8) :
    st0 >>> s = 1 ∨ st0 >>> s = 2 ∨ st0 >>> s = 4 ∨ st0 >>> s = 8 := by
  rw [Nat.shiftRight_eq_div_pow] at h8 ⊢
  rcases hst0 with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases s <;> simp_all

theorem coc_hd0 {st0 : ℕ} : 1 ≤ MicroGrid.node0 (jlo0Const + st0 * (KW * 0)) / (BCUT + 1) := by
  have := kKnotAnchor.down.2.2.2; unfold BCUT; rw [mul_zero, mul_zero, add_zero]; omega


theorem coc_prevK0_zero {w k base step : ℕ} {f : ℕ → ℕ} {p : ℕ}
    (h : p = word (2 ^ w) k (fun t => f (base + t))) :
    p = word (2 ^ w) k (fun t => f (base + step * 0 + t)) := by
  simpa only [mul_zero, add_zero] using h

theorem coc_kw0_le (r : ℕ) : KW * 0 ≤ r := by
  rw [mul_zero]; exact Nat.zero_le r


set_option maxHeartbeats 1600000 in
theorem checkOneClass_sound {sp : ModSpec} (hsv : SpecValid sp)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    (hst_le8 : ∀ k, 2 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8)
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    {kcs : List KnotChunk} (hkcs_len : kcs.length = nChunkW sp.st0)
    (hkcs_v : ∀ ch < nChunkW sp.st0, KnotChunkValid sp.st0 ch (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩))
    {h1Totals : List ℕ} (h1len : h1Totals.length = sp.phi)
    (h1get : ∀ c (hc : c < sp.phi), h1Totals[c]'(h1len ▸ hc) = wheelCountQ W9 sp.q (elemIdx sp c) BCUT)
    {l1 l2 l3 l4 l5 l6 l7 : List LevelSum}
    {w2 w3 w4 w5 w6 w7 : ℕ}
    (hw_bd : 16 ≤ w2 ∧ w2 ≤ 20 ∧ 16 ≤ w3 ∧ w3 ≤ 20 ∧ 16 ≤ w4 ∧ w4 ≤ 20 ∧
             16 ≤ w5 ∧ w5 ≤ 20 ∧ 16 ≤ w6 ∧ w6 ≤ 20 ∧ 16 ≤ w7 ∧ w7 ≤ 20)
    {c : ℕ} (hc : c < sp.phi)
    (hs1 : ∀ m, jloQ (shOf sp 1) - 1 ≤ m →
      (∑ i ∈ range (m + 1), cntK sp c 1 i) = (l1.getD c emptyLevelSum).cbL ∧
      (∑ i ∈ range (m + 1), i * cntK sp c 1 i) = (l1.getD c emptyLevelSum).w0L)
    (hsK : ∀ (k w : ℕ) (ls : LevelSum),
      ((k = 2 ∧ w = w2 ∧ ls = l2.getD c emptyLevelSum) ∨
       (k = 3 ∧ w = w3 ∧ ls = l3.getD c emptyLevelSum) ∨
       (k = 4 ∧ w = w4 ∧ ls = l4.getD c emptyLevelSum) ∨
       (k = 5 ∧ w = w5 ∧ ls = l5.getD c emptyLevelSum) ∨
       (k = 6 ∧ w = w6 ∧ ls = l6.getD c emptyLevelSum) ∨
       (k = 7 ∧ w = w7 ∧ ls = l7.getD c emptyLevelSum)) →
      let sh := shOf sp k
      let st := sp.st0 >>> sh
      let sLoU := jloQ sh - st + 1
      let sLoL := sLoU - k
      ls.cbL = ∑ i ∈ range sLoL, gTruncK sp c k i ∧
      ls.w0L = ∑ i ∈ range sLoL, i * gTruncK sp c k i ∧
      ls.cbU = ∑ i ∈ range sLoU, gTruncK sp c k i ∧
      ls.w0U = ∑ i ∈ range sLoU, i * gTruncK sp c k i ∧
      ls.prevK0 = word (2 ^ w) k (fun t => gTruncK sp c k (sLoL + t)) ∧
      ls.chunks.length = nChunkW sp.st0 ∧
      (∀ ch < nChunkW sp.st0,
        ls.chunks.getD ch 0 = word (2 ^ w) (st * KW) (fun u => gTruncK sp c k (sLoU + st * KW * ch + u))) ∧
      (∀ i, gTruncK sp c k i < 2 ^ w))
    (hrun : checkOneClass sp
      ⟨mkLevelMasks sp.st0 2 (shOf sp 2) w2, mkLevelMasks sp.st0 3 (shOf sp 3) w3,
       mkLevelMasks sp.st0 4 (shOf sp 4) w4, mkLevelMasks sp.st0 5 (shOf sp 5) w5,
       mkLevelMasks sp.st0 6 (shOf sp 6) w6, mkLevelMasks sp.st0 7 (shOf sp 7) w7⟩
      kcs (kcs.map (mkChunkPrep sp logDs)) logDs h1Totals l1 l2 l3 l4 l5 l6 l7 c = true) :
    let xOf := fun r => MicroGrid.node0 (jlo0Const + sp.st0 * r)
    (∀ r < nKnotsOf sp.st0,
      (xOf (r + 1) : ℝ) / (sp.phi : ℝ) - 4 * √(xOf r : ℝ) ≤ psiMod (xOf r) sp.q (elemIdx sp c)) ∧
    (∀ r, 1 ≤ r → r < nKnotsOf sp.st0 →
      psiMod (xOf r) sp.q (elemIdx sp c) ≤ (xOf (r - 1) : ℝ) / (sp.phi : ℝ) + 4 * √(xOf (r - 1) : ℝ)) := by
  intro xOf
  set cm : ClassMasks6 :=
    ⟨mkLevelMasks sp.st0 2 (shOf sp 2) w2, mkLevelMasks sp.st0 3 (shOf sp 3) w3,
     mkLevelMasks sp.st0 4 (shOf sp 4) w4, mkLevelMasks sp.st0 5 (shOf sp 5) w5,
     mkLevelMasks sp.st0 6 (shOf sp 6) w6, mkLevelMasks sp.st0 7 (shOf sp 7) w7⟩
  have hst0 := sv_st0 hsv
  have hst_vals : ∀ k, 2 ≤ k → k ≤ 7 →
      let sh := shOf sp k; let st := sp.st0 >>> sh
      (st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 8) ∧ (1 <<< sh) * st = sp.st0 ∧ 16 ≤ jloQ sh ∧ k ≤ st * KW := by
    intro k hk2 hk7
    have ⟨_, hsh3, hdvd⟩ := sv_sh_ok hsv (by omega) hk7
    have h8 := hst_le8 k hk2 hk7
    generalize shOf sp k = s at hsh3 hdvd h8 ⊢
    have hst1 : 1 ≤ sp.st0 >>> s := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_pos (Nat.le_of_dvd (by rcases hst0 with h | h | h | h | h | h <;> omega) hdvd) (Nat.two_pow_pos s)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact st_div_pow_vals hst0 hsh3 hdvd h8
    · rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]; exact Nat.mul_div_cancel' hdvd
    · unfold jloQ jlo0Const; interval_cases s <;> decide
    · unfold KW; exact Nat.le_trans hk7 (Nat.le_trans (by decide : 7 ≤ 1 * 1024) (Nat.mul_le_mul_right 1024 hst1))
  have hpk_le8 : ∀ k, 2 ≤ k → k ≤ 7 → (1 : ℕ) <<< shOf sp k ≤ 16 := fun k hk2 hk7 => by
    rw [Nat.one_shiftLeft]
    exact (Nat.pow_le_pow_right (by decide) (sv_sh_ok hsv (by omega) hk7).2.1).trans (by decide)
  have hjlo_mul : ∀ k, 1 ≤ k → k ≤ 7 → (1 <<< shOf sp k) * jloQ (shOf sp k) = jlo0Const := fun k hk1 hk7 => by
    have hsh := (sv_sh_ok hsv hk1 hk7).2.1
    unfold jloQ jlo0Const; interval_cases (shOf sp k) <;> decide
  set s1 := l1.getD c emptyLevelSum
  let b1Lo : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) - 1260 * (s1.cbL : ℝ))
  let b1Hi : ℝ := ((1 <<< shOf sp 1 : ℕ) : ℝ) * ((1260 * 4096 : ℝ) * (s1.w0L : ℝ) + (1260 * 4096 : ℝ) * (s1.cbL : ℝ))
  have h2 := hsK 2 w2 (l2.getD c emptyLevelSum) (Or.inl ⟨rfl, rfl, rfl⟩)
  have h3 := hsK 3 w3 (l3.getD c emptyLevelSum) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have h4 := hsK 4 w4 (l4.getD c emptyLevelSum) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  have h5 := hsK 5 w5 (l5.getD c emptyLevelSum) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  have h6 := hsK 6 w6 (l6.getD c emptyLevelSum) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  have h7 := hsK 7 w7 (l7.getD c emptyLevelSum) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
  have hloop : ∀ (remCh ch dCur scLP scLN scHP scHN p2 p3 p4 p5 p6 p7 : ℕ)
      (cur : LongEntry) (rem : List (ℕ × LongEntry)),
      ch + remCh = nChunkW sp.st0 →
      JumpTableValid sp c ((dCur, cur) :: rem) →
      (ch < nChunkW sp.st0 → dCur ≤ xOf (KW * ch) / (BCUT + 1)) →
      ((scLP : ℝ) - (scLN : ℝ) = b1Lo - baseHiK sp c 2 ch + baseLoK sp c 3 ch - baseHiK sp c 4 ch +
        baseLoK sp c 5 ch - baseHiK sp c 6 ch + baseLoK sp c 7 ch) →
      ((scHP : ℝ) - (scHN : ℝ) = b1Hi - baseLoK sp c 2 ch + baseHiK sp c 3 ch - baseLoK sp c 4 ch +
        baseHiK sp c 5 ch - baseLoK sp c 6 ch + baseHiK sp c 7 ch) →
      p2 = word (2 ^ w2) 2 (fun t => gTruncK sp c 2 (jloQ (shOf sp 2) - (sp.st0 >>> shOf sp 2) + 1 - 2 + (sp.st0 >>> shOf sp 2) * KW * ch + t)) →
      p3 = word (2 ^ w3) 3 (fun t => gTruncK sp c 3 (jloQ (shOf sp 3) - (sp.st0 >>> shOf sp 3) + 1 - 3 + (sp.st0 >>> shOf sp 3) * KW * ch + t)) →
      p4 = word (2 ^ w4) 4 (fun t => gTruncK sp c 4 (jloQ (shOf sp 4) - (sp.st0 >>> shOf sp 4) + 1 - 4 + (sp.st0 >>> shOf sp 4) * KW * ch + t)) →
      p5 = word (2 ^ w5) 5 (fun t => gTruncK sp c 5 (jloQ (shOf sp 5) - (sp.st0 >>> shOf sp 5) + 1 - 5 + (sp.st0 >>> shOf sp 5) * KW * ch + t)) →
      p6 = word (2 ^ w6) 6 (fun t => gTruncK sp c 6 (jloQ (shOf sp 6) - (sp.st0 >>> shOf sp 6) + 1 - 6 + (sp.st0 >>> shOf sp 6) * KW * ch + t)) →
      p7 = word (2 ^ w7) 7 (fun t => gTruncK sp c 7 (jloQ (shOf sp 7) - (sp.st0 >>> shOf sp 7) + 1 - 7 + (sp.st0 >>> shOf sp 7) * KW * ch + t)) →
      checkClassStream sp cm (kcs.drop ch) ((kcs.map (mkChunkPrep sp logDs)).drop ch) cur rem scLP scLN scHP scHN p2 p3 p4 p5 p6 p7
        ((l2.getD c emptyLevelSum).chunks.drop ch)
        ((l3.getD c emptyLevelSum).chunks.drop ch)
        ((l4.getD c emptyLevelSum).chunks.drop ch)
        ((l5.getD c emptyLevelSum).chunks.drop ch)
        ((l6.getD c emptyLevelSum).chunks.drop ch)
        ((l7.getD c emptyLevelSum).chunks.drop ch) = true →
      (∀ r, KW * ch ≤ r → r < nKnotsOf sp.st0 →
        (xOf (r + 1) : ℝ) / (sp.phi : ℝ) - 4 * √(xOf r : ℝ) ≤ psiMod (xOf r) sp.q (elemIdx sp c)) ∧
      (∀ r, KW * ch ≤ r → 1 ≤ r → r < nKnotsOf sp.st0 →
        psiMod (xOf r) sp.q (elemIdx sp c) ≤ (xOf (r - 1) : ℝ) / (sp.phi : ℝ) + 4 * √(xOf (r - 1) : ℝ)) := by
    intro remCh; induction remCh with
    | zero =>
      intro ch _ _ _ _ _ _ _ _ _ _ _ _ _ hsum _ _ _ _ _ _ _ _ _ _ _
      have hge : nKnotsOf sp.st0 ≤ KW * ch := by
        rw [show ch = nChunkW sp.st0 by omega]
        unfold nChunkW nKnotsOf jhi0Const jlo0Const KW
        rcases hst0 with h | h | h | h | h | h <;> rw [h] <;> decide
      exact ⟨fun r hr1 hr2 => by omega, fun r hr1 _ hr2 => by omega⟩
    | succ remCh ih =>
      intro ch dCur scLP scLN scHP scHN p2 p3 p4 p5 p6 p7 cur rem hsum hjtv hdle hInvL hInvH
        hp2 hp3 hp4 hp5 hp6 hp7 hst_run
      have hch_lt : ch < nChunkW sp.st0 := by omega
      have hkcs_cons : kcs.drop ch = (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩) :: kcs.drop (ch + 1) := by
        rw [List.getD_eq_getElem _ _ (hkcs_len.symm ▸ hch_lt)]
        exact List.drop_eq_getElem_cons (hkcs_len.symm ▸ hch_lt)
      have hdrop_hd : ∀ (xs : List ℕ), xs.length = nChunkW sp.st0 →
          (xs.drop ch).headD 0 = xs.getD ch 0 ∧ (xs.drop ch).tail = xs.drop (ch + 1) := fun xs hxl => by
        rw [List.drop_eq_getElem_cons (hxl.symm ▸ hch_lt), List.getD_eq_getElem _ _ (hxl.symm ▸ hch_lt)]
        exact ⟨rfl, rfl⟩
      set kc := kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩
      have hpreps_cons : (kcs.map (mkChunkPrep sp logDs)).drop ch =
          mkChunkPrep sp logDs kc :: (kcs.map (mkChunkPrep sp logDs)).drop (ch + 1) := by
        rw [← List.map_drop, hkcs_cons, List.map_cons, List.map_drop]
      rw [hkcs_cons, hpreps_cons] at hst_run
      unfold checkClassStream at hst_run
      dsimp only at hst_run
      by_cases hsc_ok : (Nat.ble (scLP + 1) ((1 : ℕ) <<< 94) && Nat.ble (scLN + 1) ((1 : ℕ) <<< 94) &&
          Nat.ble (scHP + 1) ((1 : ℕ) <<< 94) && Nat.ble (scHN + 1) ((1 : ℕ) <<< 94)) = true
      swap
      · rw [Bool.eq_false_iff.mpr hsc_ok] at hst_run; simp at hst_run
      rw [hsc_ok] at hst_run
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst_run
      simp only [Bool.and_eq_true, Nat.one_shiftLeft] at hsc_ok
      have hscLP_lt : scLP < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.1.1.1
      have hscLN_lt : scLN < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.1.1.2
      have hscHP_lt : scHP < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.1.2
      have hscHN_lt : scHN < 2 ^ 94 := Nat.le_of_ble_eq_true hsc_ok.2
      have hs2 := coc_stepK hst_le8 hst_vals hch_lt 2 w2 p2 (l2.getD c emptyLevelSum) (by decide) (by decide) hw_bd.1 hw_bd.2.1
        h2.2.2.2.2.2.1 (h2.2.2.2.2.2.2.1 ch hch_lt) hp2 h2.2.2.2.2.2.2.2
      have hs3 := coc_stepK hst_le8 hst_vals hch_lt 3 w3 p3 (l3.getD c emptyLevelSum) (by decide) (by decide) hw_bd.2.2.1 hw_bd.2.2.2.1
        h3.2.2.2.2.2.1 (h3.2.2.2.2.2.2.1 ch hch_lt) hp3 h3.2.2.2.2.2.2.2
      have hs4 := coc_stepK hst_le8 hst_vals hch_lt 4 w4 p4 (l4.getD c emptyLevelSum) (by decide) (by decide) hw_bd.2.2.2.2.1 hw_bd.2.2.2.2.2.1
        h4.2.2.2.2.2.1 (h4.2.2.2.2.2.2.1 ch hch_lt) hp4 h4.2.2.2.2.2.2.2
      have hs5 := coc_stepK hst_le8 hst_vals hch_lt 5 w5 p5 (l5.getD c emptyLevelSum) (by decide) (by decide) hw_bd.2.2.2.2.2.2.1 hw_bd.2.2.2.2.2.2.2.1
        h5.2.2.2.2.2.1 (h5.2.2.2.2.2.2.1 ch hch_lt) hp5 h5.2.2.2.2.2.2.2
      have hs6 := coc_stepK hst_le8 hst_vals hch_lt 6 w6 p6 (l6.getD c emptyLevelSum) (by decide) (by decide) hw_bd.2.2.2.2.2.2.2.2.1 hw_bd.2.2.2.2.2.2.2.2.2.1
        h6.2.2.2.2.2.1 (h6.2.2.2.2.2.2.1 ch hch_lt) hp6 h6.2.2.2.2.2.2.2
      have hs7 := coc_stepK hst_le8 hst_vals hch_lt 7 w7 p7 (l7.getD c emptyLevelSum) (by decide) (by decide) hw_bd.2.2.2.2.2.2.2.2.2.2.1 hw_bd.2.2.2.2.2.2.2.2.2.2.2
        h7.2.2.2.2.2.1 (h7.2.2.2.2.2.2.1 ch hch_lt) hp7 h7.2.2.2.2.2.2.2
      let dCU := coc_dCU sp c ch
      let dWU := coc_dWU sp c ch
      let dCL := coc_dCL sp c ch
      let dWL := coc_dWL sp c ch
      let pk := coc_pk sp
      let ck := coc_ck
      let gOL := coc_gOL sp c ch
      let gEU := coc_gEU sp c ch
      let gOU := coc_gOU sp c ch
      let gEL := coc_gEL sp c ch
      let gqLP := coc_gqLP sp c ch
      let gqLN := coc_gqLN sp c ch
      let gqHP := coc_gqHP sp c ch
      let gqHN := coc_gqHN sp c ch
      dsimp only [cm] at hst_run
      rw [hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2.1,
          hs3.2.1, hs3.2.2.1, hs3.2.2.2.1, hs3.2.2.2.2.1,
          hs4.2.1, hs4.2.2.1, hs4.2.2.2.1, hs4.2.2.2.2.1,
          hs5.2.1, hs5.2.2.1, hs5.2.2.2.1, hs5.2.2.2.2.1,
          hs6.2.1, hs6.2.2.1, hs6.2.2.2.1, hs6.2.2.2.2.1,
          hs7.2.1, hs7.2.2.1, hs7.2.2.2.1, hs7.2.2.2.2.1] at hst_run
      simp only [mkLevelMasks, word_mul_left, word_add] at hst_run
      have htot_bd : ∀ (g : ℕ → ℕ) (B : ℕ), (∀ u < KW, g u < B) → total g KW < KW * B := fun g B hB => by
        have hle : total g KW ≤ ∑ _u ∈ range KW, (B - 1) :=
          Finset.sum_le_sum fun u hu => Nat.le_pred_of_lt (hB u (mem_range.mp hu))
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
        have hBp : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hB 0 (by decide))
        rw [Nat.mul_sub_left_distrib, mul_one] at hle; unfold KW at *; omega
      have hp28 := hpk_le8 2 (by decide) (by decide); have hp38 := hpk_le8 3 (by decide) (by decide)
      have hp48 := hpk_le8 4 (by decide) (by decide); have hp58 := hpk_le8 5 (by decide) (by decide)
      have hp68 := hpk_le8 6 (by decide) (by decide); have hp78 := hpk_le8 7 (by decide) (by decide)
      have hmul3 : ∀ {p C x B : ℕ}, p ≤ 16 → x ≤ B → p * C * x ≤ 16 * C * B := fun hp hx =>
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) hx
      have hmulP : ∀ {p x B : ℕ}, p ≤ 16 → x ≤ B → p * x ≤ 16 * B := fun hp hx => Nat.mul_le_mul hp hx
      have hOL_lt : total gOL KW < 2 ^ 60 := (htot_bd gOL (2 ^ 50) fun u hu => by
        have c3 : dCL 3 u < 8 * 2 ^ 20 := hs3.2.2.2.2.2.2.2.1 u hu
        have c5 : dCL 5 u < 8 * 2 ^ 20 := hs5.2.2.2.2.2.2.2.1 u hu
        have c7 : dCL 7 u < 8 * 2 ^ 20 := hs7.2.2.2.2.2.2.2.1 u hu
        dsimp only [gOL, coc_gOL, ck, coc_ck, dCL] at *; omega).trans_le (by decide)
      have hEU_lt : total gEU KW < 2 ^ 60 := (htot_bd gEU (2 ^ 50) fun u hu => by
        have u2 : dCU 2 u < 8 * 2 ^ 20 := hs2.2.2.2.2.2.1 u hu
        have u4 : dCU 4 u < 8 * 2 ^ 20 := hs4.2.2.2.2.2.1 u hu
        have u6 : dCU 6 u < 8 * 2 ^ 20 := hs6.2.2.2.2.2.1 u hu
        dsimp only [gEU, coc_gEU, ck, coc_ck, dCU] at *; omega).trans_le (by decide)
      have hOU_lt : total gOU KW < 2 ^ 60 := (htot_bd gOU (2 ^ 50) fun u hu => by
        have u3 : dCU 3 u < 8 * 2 ^ 20 := hs3.2.2.2.2.2.1 u hu
        have u5 : dCU 5 u < 8 * 2 ^ 20 := hs5.2.2.2.2.2.1 u hu
        have u7 : dCU 7 u < 8 * 2 ^ 20 := hs7.2.2.2.2.2.1 u hu
        dsimp only [gOU, coc_gOU, ck, coc_ck, dCU] at *; omega).trans_le (by decide)
      have hEL_lt : total gEL KW < 2 ^ 60 := (htot_bd gEL (2 ^ 50) fun u hu => by
        have c2 : dCL 2 u < 8 * 2 ^ 20 := hs2.2.2.2.2.2.2.2.1 u hu
        have c4 : dCL 4 u < 8 * 2 ^ 20 := hs4.2.2.2.2.2.2.2.1 u hu
        have c6 : dCL 6 u < 8 * 2 ^ 20 := hs6.2.2.2.2.2.2.2.1 u hu
        dsimp only [gEL, coc_gEL, ck, coc_ck, dCL] at *; omega).trans_le (by decide)
      have hqLP_lt : total gqLP KW < 2 ^ 68 := (htot_bd gqLP (2 ^ 58) fun u hu => by
        have a2 := hmul3 (C := ck 2) hp28 (hs2.2.2.2.2.2.2.1 u hu).le
        have a4 := hmul3 (C := ck 4) hp48 (hs4.2.2.2.2.2.2.1 u hu).le
        have a6 := hmul3 (C := ck 6) hp68 (hs6.2.2.2.2.2.2.1 u hu).le
        change pk 2 * ck 2 * dWU 2 u + pk 4 * ck 4 * dWU 4 u + pk 6 * ck 6 * dWU 6 u < 2 ^ 58
        exact (Nat.add_le_add (Nat.add_le_add a2 a4) a6).trans_lt (by decide)).trans_le (by decide)
      have hqHN_lt : total gqHN KW < 2 ^ 68 := (htot_bd gqHN (2 ^ 58) fun u hu => by
        have a3 := hmul3 (C := ck 3) hp38 (hs3.2.2.2.2.2.2.1 u hu).le
        have a5 := hmul3 (C := ck 5) hp58 (hs5.2.2.2.2.2.2.1 u hu).le
        have a7 := hmul3 (C := ck 7) hp78 (hs7.2.2.2.2.2.2.1 u hu).le
        change pk 3 * ck 3 * dWU 3 u + pk 5 * ck 5 * dWU 5 u + pk 7 * ck 7 * dWU 7 u < 2 ^ 58
        exact (Nat.add_le_add (Nat.add_le_add a3 a5) a7).trans_lt (by decide)).trans_le (by decide)
      have hqLN_lt : total gqLN KW < 2 ^ 68 := (htot_bd gqLN (2 ^ 58) fun u hu => by
        have t3 := hmulP hp38 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs3.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 3) (hs3.2.2.2.2.2.2.2.2 u hu).le))
        have t5 := hmulP hp58 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs5.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 5) (hs5.2.2.2.2.2.2.2.2 u hu).le))
        have t7 := hmulP hp78 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs7.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 7) (hs7.2.2.2.2.2.2.2.2 u hu).le))
        have t2 := hmul3 (C := 1260 * 4096) hp28 (hs2.2.2.2.2.2.1 u hu).le
        have t4 := hmul3 (C := 1260 * 4096) hp48 (hs4.2.2.2.2.2.1 u hu).le
        have t6 := hmul3 (C := 1260 * 4096) hp68 (hs6.2.2.2.2.2.1 u hu).le
        have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t3 t5) t7) t2) t4) t6
        exact hsum.trans_lt (by decide)).trans_le (by decide)
      have hqHP_lt : total gqHP KW < 2 ^ 68 := (htot_bd gqHP (2 ^ 58) fun u hu => by
        have t3 := hmul3 (C := 1260 * 4096) hp38 (hs3.2.2.2.2.2.1 u hu).le
        have t5 := hmul3 (C := 1260 * 4096) hp58 (hs5.2.2.2.2.2.1 u hu).le
        have t7 := hmul3 (C := 1260 * 4096) hp78 (hs7.2.2.2.2.2.1 u hu).le
        have t2 := hmulP hp28 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs2.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 2) (hs2.2.2.2.2.2.2.2.2 u hu).le))
        have t4 := hmulP hp48 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs4.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 4) (hs4.2.2.2.2.2.2.2.2 u hu).le))
        have t6 := hmulP hp68 (Nat.add_le_add (Nat.mul_le_mul_left (1260 * 4097) (hs6.2.2.2.2.2.2.2.1 u hu).le) (Nat.mul_le_mul_left (ck 6) (hs6.2.2.2.2.2.2.2.2 u hu).le))
        have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t3 t5) t7) t2) t4) t6
        exact hsum.trans_lt (by decide)).trans_le (by decide)
      have h60_116 : 2 ^ 60 < 2 ^ 116 := by decide
      have h68_128 : 2 ^ 68 < 2 ^ 128 - 1 := by decide
      have hpOL := pfx2W_spec (g := gOL) (hOL_lt.trans h60_116)
      have hpEU := pfx2W_spec (g := gEU) (hEU_lt.trans h60_116)
      have hpOU := pfx2W_spec (g := gOU) (hOU_lt.trans h60_116)
      have hpEL := pfx2W_spec (g := gEL) (hEL_lt.trans h60_116)
      have hqLP := pfx1W_spec (g := gqLP) (hqLP_lt.trans h68_128)
      have hqLN := pfx1W_spec (g := gqLN) (hqLN_lt.trans h68_128)
      have hqHP := pfx1W_spec (g := gqHP) (hqHP_lt.trans h68_128)
      have hqHN := pfx1W_spec (g := gqHN) (hqHN_lt.trans h68_128)
      let fAlP := coc_fAlP sp c ch
      let fAlN := coc_fAlN sp c ch
      let fAhP := coc_fAhP sp c ch
      let fAhN := coc_fAhN sp c ch
      let fBlP := coc_fBlP sp c ch
      let fBlN := coc_fBlN sp c ch
      let fBhP := coc_fBhP sp c ch
      let fBhN := coc_fBhN sp c ch
      have mkP4 : ∀ {x : ℕ × ℕ × ℕ × ℕ} {a b c d : ℕ},
          x.1 = a ∧ x.2.1 = b ∧ x.2.2.1 = c ∧ x.2.2.2 = d → x = (a, b, c, d) := by
        rintro ⟨_, _, _, _⟩ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩; rfl
      have mkP2 : ∀ {x : ℕ × ℕ} {a b : ℕ}, x.1 = a ∧ x.2 = b → x = (a, b) := by
        rintro ⟨_, _⟩ _ _ ⟨rfl, rfl⟩; rfl
      rw [mkP4 hpOL, mkP4 hpEU, mkP4 hpOU, mkP4 hpEL,
          mkP2 hqLP, mkP2 hqLN, mkP2 hqHP, mkP2 hqHN] at hst_run
      dsimp only at hst_run
      simp only [word_mul_left, word_add] at hst_run
      cases htop : checkTopChunk sp sp.st0 scLP scLN scHP scHN kc (mkChunkPrep sp logDs kc)
          (word (2 ^ 128) KW fAlP) (word (2 ^ 128) KW fAlN)
          (word (2 ^ 128) KW fBlP) (word (2 ^ 128) KW fBlN)
          (word (2 ^ 128) KW fAhP) (word (2 ^ 128) KW fAhN)
          (word (2 ^ 128) KW fBhP) (word (2 ^ 128) KW fBhN) cur rem with
      | none =>
        dsimp only [fAlP, fAlN, fBlP, fBlN, fAhP, fAhN, fBhP, fBhN,
          coc_fAlP, coc_fAlN, coc_fBlP, coc_fBlN, coc_fAhP, coc_fAhN, coc_fBhP, coc_fBhN] at htop
        rw [htop] at hst_run; simp at hst_run
      | some pRes =>
        rcases pRes with ⟨cur', rem'⟩
        have htop_rw := htop
        dsimp only [fAlP, fAlN, fBlP, fBlN, fAhP, fAhN, fBhP, fBhN,
          coc_fAlP, coc_fAlN, coc_fBlP, coc_fBlN, coc_fAhP, coc_fAhN, coc_fBhP, coc_fBhN] at htop_rw
        rw [htop_rw] at hst_run; dsimp only at hst_run
        have hstep_alg := fun u (_ : u < KW) => coc_step_alg hst_le8 hst_vals hjlo_mul hInvL hInvH u
        have hfb_le : ∀ (g : ℕ → ℕ) (B : ℕ) (u : ℕ), u < KW → total g KW < B →
            total g (u + 1) < B ∧ (∑ v ∈ range u, total g (v + 1)) < KW * B := fun g B u hu hB => by
          have h1 : total g (u + 1) ≤ total g KW :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          have h2 : ∑ v ∈ range u, total g (v + 1) ≤ ∑ _v ∈ range u, total g KW :=
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum_of_subset (Finset.range_mono (by have := mem_range.mp hv; omega))
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
          have h3 : u * total g KW ≤ KW * total g KW := Nat.mul_le_mul_right _ hu.le
          have h4 : KW * total g KW < KW * B := Nat.mul_lt_mul_of_pos_left hB (by decide)
          exact ⟨lt_of_le_of_lt h1 hB, lt_of_le_of_lt (h2.trans h3) h4⟩
        have hst0_le64 : sp.st0 ≤ 64 := by rcases hst0 with h | h | h | h | h | h <;> omega
        have hSbd_tight : ∀ u < KW,
            fAlP u < 2 ^ 66 ∧ fAlN u < 2 ^ 66 ∧ fBlP u < 2 ^ 88 ∧ fBlN u < 2 ^ 88 ∧
            fAhP u < 2 ^ 66 ∧ fAhN u < 2 ^ 66 ∧ fBhP u < 2 ^ 88 ∧ fBhN u < 2 ^ 88 := fun u hu => by
          have bOL := hfb_le gOL (2 ^ 60) u hu hOL_lt
          have bEU := hfb_le gEU (2 ^ 60) u hu hEU_lt
          have bOU := hfb_le gOU (2 ^ 60) u hu hOU_lt
          have bEL := hfb_le gEL (2 ^ 60) u hu hEL_lt
          have bLP := (hfb_le gqLP (2 ^ 68) u hu hqLP_lt).1
          have bLN := (hfb_le gqLN (2 ^ 68) u hu hqLN_lt).1
          have bHP := (hfb_le gqHP (2 ^ 68) u hu hqHP_lt).1
          have bHN := (hfb_le gqHN (2 ^ 68) u hu hqHN_lt).1
          have h60_66 : 2 ^ 60 < 2 ^ 66 := by decide
          have hBmk : ∀ {s q : ℕ}, s < KW * 2 ^ 60 → q < 2 ^ 68 → sp.st0 * s + q < 2 ^ 88 := fun {s q} hs hq =>
            calc sp.st0 * s + q ≤ 64 * (KW * 2 ^ 60) + 2 ^ 68 :=
                  Nat.add_le_add (Nat.mul_le_mul hst0_le64 hs.le) hq.le
              _ < 2 ^ 88 := by decide
          exact ⟨bOL.1.trans h60_66, bEU.1.trans h60_66, hBmk bEU.2 bLP, hBmk bOL.2 bLN,
            bOU.1.trans h60_66, bEL.1.trans h60_66, hBmk bEL.2 bHP, hBmk bOU.2 bHN⟩
        have hkcv := hkcs_v ch hch_lt
        obtain ⟨hvc_eq, hj0_eq, hX_eq, hmulX_eq, hXp_eq, hXn_eq, hX40, hXmono⟩ := hkcv
        have hj_le_jhi : ∀ u < kc.validCnt, jlo0Const + sp.st0 * (KW * ch) + sp.st0 * u ≤ jhi0Const := fun u hu => by
          rw [hvc_eq] at hu
          have hru : KW * ch + u < nKnotsOf sp.st0 := by clear * - hu; omega
          have hdiv : (jhi0Const - jlo0Const) / sp.st0 * sp.st0 = jhi0Const - jlo0Const := by
            unfold jhi0Const jlo0Const; rcases hst0 with h | h | h | h | h | h <;> rw [h] <;> decide
          unfold nKnotsOf at hru
          have : sp.st0 * (KW * ch + u) ≤ (jhi0Const - jlo0Const) / sp.st0 * sp.st0 := by
            rw [mul_comm sp.st0]; exact Nat.mul_le_mul_right _ (by omega)
          rw [hdiv] at this; unfold jhi0Const jlo0Const at *; linarith only [this]
        have hshort_u : ∀ u < kc.validCnt, ShortAt0 sp c (kc.j0Base + sp.st0 * u)
            (fAlP u) (fAlN u) (fBlP u) (fBlN u) (fAhP u) (fAhN u) (fBhP u) (fBhN u) scLP scLN scHP scHN :=
          fun u hu => coc_short_u hsv hst_vals hjlo_mul hs1 hscLP_lt hscLN_lt hscHP_lt hscHN_lt
            hvc_eq hj0_eq hj_le_jhi hSbd_tight hstep_alg u hu
        obtain ⟨dCur', hjtv', hd_end, hpts⟩ := checkTopChunk_sound hsv
          (mkChunkPrep_xlLo sp logDs kc) (mkChunkPrep_s0pXn sp logDs kc) (mkChunkPrep_s0pXp sp logDs kc)
          (by rw [hvc_eq]; exact min_le_right ..) hX_eq hmulX_eq hXp_eq hXn_eq hX40
          (fun u hu => by
            have b := hSbd_tight u hu
            have h66 : 2 ^ 66 < 2 ^ 128 := by decide
            have h88 : 2 ^ 88 < 2 ^ 128 := by decide
            exact ⟨b.1.trans h66, b.2.1.trans h66, b.2.2.1.trans h88, b.2.2.2.1.trans h88,
              b.2.2.2.2.1.trans h66, b.2.2.2.2.2.1.trans h66, b.2.2.2.2.2.2.1.trans h88, b.2.2.2.2.2.2.2.trans h88⟩)
          (fun u _ => by dsimp only [xOf]; rw [hj0_eq]; exact congrArg MicroGrid.node0 (by ring))
          (fun u _ => by dsimp only; rw [ite_eq_right (by clear * -; omega)]; exact congrArg xOf (by clear * -; omega))
          hXmono
          (fun u hu => by rw [hj0_eq]; exact (hj_le_jhi u hu).trans (by decide))
          (by rw [hj0_eq]; omega)
          hjtv
          (fun _ => by simpa only [add_zero] using hdle hch_lt)
          hshort_u htop
        have hlast_alg := hstep_alg (KW - 1) (by decide)
        have hcut_next : ∀ k, 2 ≤ k → k ≤ 7 →
            jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * (KW - 1) + 1 =
              jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 + (sp.st0 >>> shOf sp k) * KW * (ch + 1) ∧
            jloQ (shOf sp k) + (sp.st0 >>> shOf sp k) * KW * ch - k + (sp.st0 >>> shOf sp k) * (KW - 1) + 1 =
              jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 - k + (sp.st0 >>> shOf sp k) * KW * (ch + 1) := fun k hk2 hk7 => by
          have hv := hst_vals k hk2 hk7
          have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by rcases hv.1 with h | h | h | h <;> omega
          have hst8 := hst_le8 k hk2 hk7
          have h16 := hv.2.2.1
          have hmul : (sp.st0 >>> shOf sp k) * KW * (ch + 1) =
              (sp.st0 >>> shOf sp k) * KW * ch + (sp.st0 >>> shOf sp k) * (KW - 1) + (sp.st0 >>> shOf sp k) := by
            unfold KW; ring
          clear * - hst1 hst8 h16 hmul hk7; omega
        have hInvL' : ((scLP + (kc.j0Base + sp.st0 * (KW - 1)) * total gOL KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gEU (u + 1)) + total gqLP KW : ℕ) : ℝ) -
            ((scLN + (kc.j0Base + sp.st0 * (KW - 1)) * total gEU KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gOL (u + 1)) + total gqLN KW : ℕ) : ℝ) =
            b1Lo - baseHiK sp c 2 (ch + 1) + baseLoK sp c 3 (ch + 1) - baseHiK sp c 4 (ch + 1) +
            baseLoK sp c 5 (ch + 1) - baseHiK sp c 6 (ch + 1) + baseLoK sp c 7 (ch + 1) := by
          have h := hlast_alg.1
          rw [hj0_eq, add_assoc (scLP + _), add_assoc (scLN + _)]
          simp only [show KW - 1 + 1 = KW by decide,
            (hcut_next 2 (by decide) (by decide)).1, (hcut_next 3 (by decide) (by decide)).2,
            (hcut_next 4 (by decide) (by decide)).1, (hcut_next 5 (by decide) (by decide)).2,
            (hcut_next 6 (by decide) (by decide)).1, (hcut_next 7 (by decide) (by decide)).2] at h
          exact h
        have hInvH' : ((scHP + (kc.j0Base + sp.st0 * (KW - 1)) * total gOU KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gEL (u + 1)) + total gqHP KW : ℕ) : ℝ) -
            ((scHN + (kc.j0Base + sp.st0 * (KW - 1)) * total gEL KW +
            sp.st0 * (∑ u ∈ range (KW - 1), total gOU (u + 1)) + total gqHN KW : ℕ) : ℝ) =
            b1Hi - baseLoK sp c 2 (ch + 1) + baseHiK sp c 3 (ch + 1) - baseLoK sp c 4 (ch + 1) +
            baseHiK sp c 5 (ch + 1) - baseLoK sp c 6 (ch + 1) + baseHiK sp c 7 (ch + 1) := by
          have h := hlast_alg.2
          rw [hj0_eq, add_assoc (scHP + _), add_assoc (scHN + _)]
          simp only [show KW - 1 + 1 = KW by decide,
            (hcut_next 2 (by decide) (by decide)).2, (hcut_next 3 (by decide) (by decide)).1,
            (hcut_next 4 (by decide) (by decide)).2, (hcut_next 5 (by decide) (by decide)).1,
            (hcut_next 6 (by decide) (by decide)).2, (hcut_next 7 (by decide) (by decide)).1] at h
          exact h
        rw [(hdrop_hd _ h2.2.2.2.2.2.1).2, (hdrop_hd _ h3.2.2.2.2.2.1).2,
            (hdrop_hd _ h4.2.2.2.2.2.1).2, (hdrop_hd _ h5.2.2.2.2.2.1).2,
            (hdrop_hd _ h6.2.2.2.2.2.1).2, (hdrop_hd _ h7.2.2.2.2.2.1).2] at hst_run
        have hd_next : ch + 1 < nChunkW sp.st0 → dCur' ≤ xOf (KW * (ch + 1)) / (BCUT + 1) := fun hch1 => by
          have hfull_prev : KW ≤ nKnotsOf sp.st0 - KW * ch := by
            have : KW * (ch + 1) < nKnotsOf sp.st0 := kw_succ_lt_nKnots hst0 hch1
            rw [mul_add, mul_one] at this; clear * - this; omega
          have hvcW : kc.validCnt = KW := by rw [hvc_eq, min_eq_right hfull_prev]
          have hde := hd_end (by rw [hvcW]; decide)
          rw [hvcW] at hde
          have hkcv1 := hkcs_v (ch + 1) hch1
          have hvc1_pos : 0 < (kcs.getD (ch + 1) ⟨0, 0, 0, 0, 0, 0⟩).validCnt := by
            rw [hkcv1.1]
            have : KW * (ch + 1) < nKnotsOf sp.st0 := kw_succ_lt_nKnots hst0 hch1
            exact lt_min (by clear * - this; omega) (by decide)
          have hstep_x := (hkcv1.2.2.2.2.2.2.2 0 hvc1_pos).1
          dsimp only at hstep_x
          rw [ite_eq_right (by clear * -; unfold KW; omega), add_zero] at hstep_x
          have hidx_eq : KW * ch + (KW - 1) = KW * (ch + 1) - 1 := by clear * -; unfold KW; omega
          rw [hidx_eq] at hde
          exact hde.trans (Nat.div_le_div_right hstep_x)
        obtain ⟨hlo_t, hhi_t⟩ := ih (ch + 1) dCur' _ _ _ _ _ _ _ _ _ _ cur' rem'
          (by omega) hjtv' hd_next hInvL' hInvH'
          hs2.1 hs3.1 hs4.1 hs5.1 hs6.1 hs7.1 hst_run
        constructor
        · intro r hr1 hr2
          by_cases hrc : r < KW * (ch + 1)
          · have hu : r - KW * ch < kc.validCnt := by clear * - hvc_eq hr1 hr2 hrc; rw [hvc_eq]; unfold KW at *; omega
            have hp := (hpts (r - KW * ch) hu).1
            rwa [show KW * ch + (r - KW * ch) = r by clear * - hr1; omega] at hp
          · exact hlo_t r (by clear * - hrc; omega) hr2
        · intro r hr1 hrpos hr2
          by_cases hrc : r < KW * (ch + 1)
          · have hu : r - KW * ch < kc.validCnt := by clear * - hvc_eq hr1 hr2 hrc; rw [hvc_eq]; unfold KW at *; omega
            have hp := (hpts (r - KW * ch) hu).2
            have heq_r : KW * ch + (r - KW * ch) = r := by clear * - hr1; omega
            have hne_r : r ≠ 0 := by clear * - hrpos; omega
            dsimp only at hp
            rw [heq_r, ite_eq_right hne_r] at hp
            exact hp
          · exact hhi_t r (by clear * - hrc; omega) hrpos hr2
  unfold checkOneClass at hrun
  cases hlt : buildLongTable sp logDs h1Totals c with
  | none => simp [hlt] at hrun
  | some tab =>
    rw [hlt] at hrun
    obtain ⟨e0, rest, htab_eq, hjtv⟩ := buildLongTable_sound hsv hwheel hc hLog h1len h1get hlt
    rw [htab_eq] at hrun hjtv
    dsimp only at hrun
    let s2 := l2.getD c emptyLevelSum; let s3 := l3.getD c emptyLevelSum
    let s4 := l4.getD c emptyLevelSum; let s5 := l5.getD c emptyLevelSum
    let s6 := l6.getD c emptyLevelSum; let s7 := l7.getD c emptyLevelSum
    let k4096 := 1260 * 4096; let p1 := 1 <<< shOf sp 1
    let scLP0 := p1 * k4096 * s1.w0L +
      cm.m3.pk * cm.m3.ck * s3.w0L + cm.m5.pk * cm.m5.ck * s5.w0L + cm.m7.pk * cm.m7.ck * s7.w0L
    let scLN0 := p1 * 1260 * s1.cbL +
      cm.m2.pk * (cm.m2.ck * s2.w0U + k4096 * s2.cbU) + cm.m3.pk * 1260 * s3.cbL +
      cm.m4.pk * (cm.m4.ck * s4.w0U + k4096 * s4.cbU) + cm.m5.pk * 1260 * s5.cbL +
      cm.m6.pk * (cm.m6.ck * s6.w0U + k4096 * s6.cbU) + cm.m7.pk * 1260 * s7.cbL
    let scHP0 := p1 * (k4096 * s1.w0L + k4096 * s1.cbL) +
      cm.m2.pk * 1260 * s2.cbL + cm.m3.pk * (cm.m3.ck * s3.w0U + k4096 * s3.cbU) +
      cm.m4.pk * 1260 * s4.cbL + cm.m5.pk * (cm.m5.ck * s5.w0U + k4096 * s5.cbU) +
      cm.m6.pk * 1260 * s6.cbL + cm.m7.pk * (cm.m7.ck * s7.w0U + k4096 * s7.cbU)
    let scHN0 := cm.m2.pk * cm.m2.ck * s2.w0L + cm.m4.pk * cm.m4.ck * s4.w0L + cm.m6.pk * cm.m6.ck * s6.w0L
    have hInvL0 : (scLP0 : ℝ) - (scLN0 : ℝ) =
        b1Lo - baseHiK sp c 2 0 + baseLoK sp c 3 0 - baseHiK sp c 4 0 +
        baseLoK sp c 5 0 - baseHiK sp c 6 0 + baseLoK sp c 7 0 := by
      dsimp only [scLP0, scLN0, k4096, p1, b1Lo, baseLoK, baseHiK, cm, mkLevelMasks, s1, s2, s3, s4, s5, s6, s7]
      simp only [mul_zero, add_zero]
      rw [← h2.2.2.1, ← h2.2.2.2.1, ← h3.1, ← h3.2.1, ← h4.2.2.1, ← h4.2.2.2.1,
          ← h5.1, ← h5.2.1, ← h6.2.2.1, ← h6.2.2.2.1, ← h7.1, ← h7.2.1]
      push_cast; ring
    have hInvH0 : (scHP0 : ℝ) - (scHN0 : ℝ) =
        b1Hi - baseLoK sp c 2 0 + baseHiK sp c 3 0 - baseLoK sp c 4 0 +
        baseHiK sp c 5 0 - baseLoK sp c 6 0 + baseHiK sp c 7 0 := by
      dsimp only [scHP0, scHN0, k4096, p1, b1Hi, baseLoK, baseHiK, cm, mkLevelMasks, s1, s2, s3, s4, s5, s6, s7]
      simp only [mul_zero, add_zero]
      rw [← h2.1, ← h2.2.1, ← h3.2.2.1, ← h3.2.2.2.1, ← h4.1, ← h4.2.1,
          ← h5.2.2.1, ← h5.2.2.2.1, ← h6.1, ← h6.2.1, ← h7.2.2.1, ← h7.2.2.2.1]
      push_cast; ring
    have hd0 : 0 < nChunkW sp.st0 → 1 ≤ xOf (KW * 0) / (BCUT + 1) := fun _ => coc_hd0
    have hres := hloop (nChunkW sp.st0) 0 1 scLP0 scLN0 scHP0 scHN0 s2.prevK0 s3.prevK0 s4.prevK0 s5.prevK0 s6.prevK0 s7.prevK0 e0 rest
      (Nat.zero_add _) hjtv hd0 hInvL0 hInvH0
      (coc_prevK0_zero h2.2.2.2.2.1)
      (coc_prevK0_zero h3.2.2.2.2.1)
      (coc_prevK0_zero h4.2.2.2.2.1)
      (coc_prevK0_zero h5.2.2.2.2.1)
      (coc_prevK0_zero h6.2.2.2.2.1)
      (coc_prevK0_zero h7.2.2.2.2.1)
      hrun
    exact ⟨fun r hr => hres.1 r (coc_kw0_le r) hr, fun r hr1 hr2 => hres.2 r (coc_kw0_le r) hr1 hr2⟩


theorem checkClassRange_sound {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : ℕ} {kcs : List KnotChunk}
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} {l1 l2 l3 l4 l5 l6 l7 : List LevelSum} {lo cnt : ℕ}
    (h : checkClassRange sp w2 w3 w4 w5 w6 w7 kcs logDs l1 l2 l3 l4 l5 l6 l7 lo cnt = true) :
    ∀ c, lo ≤ c → c < lo + cnt →
      checkOneClass sp (mkModMasks sp w2 w3 w4 w5 w6 w7) kcs (kcs.map (mkChunkPrep sp logDs)) logDs (mkH1Totals sp l1)
        l1 l2 l3 l4 l5 l6 l7 c = true := by
  unfold checkClassRange at h; dsimp only at h
  have hloop : ∀ r i,
      checkClassLoop sp (mkModMasks sp w2 w3 w4 w5 w6 w7) kcs (kcs.map (mkChunkPrep sp logDs)) logDs (mkH1Totals sp l1)
        l1 l2 l3 l4 l5 l6 l7 i r = true →
      ∀ c, i ≤ c → c < i + r →
        checkOneClass sp (mkModMasks sp w2 w3 w4 w5 w6 w7) kcs (kcs.map (mkChunkPrep sp logDs)) logDs (mkH1Totals sp l1)
          l1 l2 l3 l4 l5 l6 l7 c = true := by
    intro r; induction r with
    | zero => intro i _ c h1 h2; omega
    | succ r ih =>
      intro i hl c h1 h2
      unfold checkClassLoop at hl
      split_ifs at hl with hc
      by_cases hci : c = i
      · rwa [hci]
      · exact ih (i + 1) hl c (by omega) (by omega)
  exact hloop cnt lo h


abbrev LvlBatchOk (sp : ModSpec) (k w : ℕ) (l : List LevelSum) : Prop :=
  l.length = sp.phi ∧ 16 ≤ w ∧ w ≤ 20 ∧
  ∀ c < sp.phi,
    l.getD c (summarizeLevel sp.st0 k (shOf sp k) w 0) =
      summarizeLevel sp.st0 k (shOf sp k) w
        (word (2 ^ w) (lenK (shOf sp k) k)
          (fun s => countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) (k * origQ (shOf sp k) + s))) ∧
    ∀ s < lenK (shOf sp k) k,
      countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) (k * origQ (shOf sp k) + s) < 2 ^ w


theorem verifyModSplit_sound {sp : ModSpec} (hsv : SpecValid sp)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    (hst_le8 : ∀ k, 2 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8)
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    {kcs : List KnotChunk} (hkcs : buildKnotChunks sp.st0 = some kcs)
    {w1 w2 w3 w4 w5 w6 w7 : ℕ} {l1 l2 l3 l4 l5 l6 l7 : List LevelSum}
    (he1 : LvlBatchOk sp 1 w1 l1) (he2 : LvlBatchOk sp 2 w2 l2)
    (he3 : LvlBatchOk sp 3 w3 l3) (he4 : LvlBatchOk sp 4 w4 l4)
    (he5 : LvlBatchOk sp 5 w5 l5) (he6 : LvlBatchOk sp 6 w6 l6)
    (he7 : LvlBatchOk sp 7 w7 l7)
    (hcls : ∀ c < sp.phi,
      checkOneClass sp (mkModMasks sp w2 w3 w4 w5 w6 w7) kcs (kcs.map (mkChunkPrep sp logDs)) logDs (mkH1Totals sp l1)
        l1 l2 l3 l4 l5 l6 l7 c = true) :
    ∀ a x : ℕ, a < sp.q → a.Coprime sp.q → XLO ≤ x → x ≤ XHI →
      |psiMod x sp.q a - (x : ℝ) / (sp.q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have hst0 := sv_st0 hsv
  obtain ⟨hkcs_len, hkcs_v, hXHI⟩ := buildKnotChunks_sound hst0 hkcs
  have hgetD_eq : ∀ {k : ℕ} {l : List LevelSum} (hll : l.length = sp.phi) (c : ℕ) (hc : c < sp.phi) (d : LevelSum),
      l.getD c emptyLevelSum = l.getD c d := fun hll c hc d => by
    rw [List.getD_eq_getElem _ _ (hll.symm ▸ hc), List.getD_eq_getElem _ _ (hll.symm ▸ hc)]
  have h1spec : ∀ c < sp.phi,
      (l1.getD c emptyLevelSum).cbL = ∑ s ∈ range (totalLenQ (shOf sp 1)), cntK sp c 1 (origQ (shOf sp 1) + s) ∧
      ∀ m, jloQ (shOf sp 1) - 1 ≤ m →
        (∑ i ∈ range (m + 1), cntK sp c 1 i) = (l1.getD c emptyLevelSum).cbL ∧
        (∑ i ∈ range (m + 1), i * cntK sp c 1 i) = (l1.getD c emptyLevelSum).w0L := fun c hc => by
    obtain ⟨hlen1, hw1, _, hg1⟩ := he1
    obtain ⟨heq1, hbd1⟩ := hg1 c hc
    have hs := summarizeLevel1_spec (q := sp.q) (a := elemIdx sp c) (sv_sh_ok hsv (k := 1) (by decide) (by decide)).2.1 hw1 sp.st0
      (fun s hs => by simpa [lenK] using hbd1 s (by simpa [lenK] using hs))
    rw [hgetD_eq (k := 1) hlen1 c hc (summarizeLevel sp.st0 1 (shOf sp 1) w1 0), heq1]
    dsimp only at hs; simp only [lenK, ↓reduceIte, one_mul]; exact hs
  have h1len : (mkH1Totals sp l1).length = sp.phi := by simp [mkH1Totals]
  have h1get : ∀ c (hc : c < sp.phi), (mkH1Totals sp l1)[c]'(h1len ▸ hc) = wheelCountQ W9 sp.q (elemIdx sp c) BCUT := fun c hc => by
    simp only [mkH1Totals, List.getElem_map, List.getElem_range]
    rw [(h1spec c hc).1]
    have he := sv_elem_prop hsv c hc
    have hwc := sum_countQ1_eq_wheelCountQ (q := sp.q) (sh := shOf sp 1) (a := elemIdx sp c)
      (by have := hsv.1; omega) he.2.1 (sv_sh_ok hsv (k := 1) (by decide) (by decide)).2.1
    dsimp [cntK]; rw [hwc]; by_cases h1 : elemIdx sp c = 1 <;> simp [h1]
  have hK_mk : ∀ {k w : ℕ} {l : List LevelSum} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (c : ℕ) (hc : c < sp.phi),
      LvlBatchOk sp k w l →
      let sh := shOf sp k; let st := sp.st0 >>> sh
      let ls := l.getD c emptyLevelSum
      ls.cbL = ∑ i ∈ range (jloQ sh - st + 1 - k), gTruncK sp c k i ∧
      ls.w0L = ∑ i ∈ range (jloQ sh - st + 1 - k), i * gTruncK sp c k i ∧
      ls.cbU = ∑ i ∈ range (jloQ sh - st + 1), gTruncK sp c k i ∧
      ls.w0U = ∑ i ∈ range (jloQ sh - st + 1), i * gTruncK sp c k i ∧
      ls.prevK0 = word (2 ^ w) k (fun t => gTruncK sp c k (jloQ sh - st + 1 - k + t)) ∧
      ls.chunks.length = nChunkW sp.st0 ∧
      (∀ ch < nChunkW sp.st0,
        ls.chunks.getD ch 0 = word (2 ^ w) (st * KW) (fun u => gTruncK sp c k (jloQ sh - st + 1 + st * KW * ch + u))) ∧
      (∀ i, gTruncK sp c k i < 2 ^ w) := by
    intro k w l hk2 hk7 c hc ⟨hll, hw1, _, hgl⟩
    obtain ⟨heq, hbd⟩ := hgl c hc
    have hsh := (sv_sh_ok hsv (by omega) hk7).2.1
    have hdvd := (sv_sh_ok hsv (by omega) hk7).2.2
    have hspec := summarizeLevelK_spec (q := sp.q) (a := elemIdx sp c) hst0 hk2 hk7 hsh hdvd (hst_le8 k hk2 hk7) hw1 hbd
    dsimp only
    rw [hgetD_eq (k := k) hll c hc (summarizeLevel sp.st0 k (shOf sp k) w 0), heq]
    have hjlo_le : jloQ (shOf sp k) ≤ jhiQ (shOf sp k) := by
      unfold jloQ jhiQ jlo0Const jhi0Const; interval_cases (shOf sp k) <;> decide
    have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by
      rw [Nat.shiftRight_eq_div_pow]
      rcases hst0 with h | h | h | h | h | h <;> rw [h] at hdvd ⊢ <;> interval_cases (shOf sp k) <;> first | omega | decide
    have hlo_eq : ∀ i, i < jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 →
        countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) i = gTruncK sp c k i := fun i hi => by
      dsimp [gTruncK, cntK]; rw [ite_eq_left (by omega)]
    have hlenK : lenK (shOf sp k) k = jhiQ (shOf sp k) - k * origQ (shOf sp k) + 1 := by
      unfold lenK; rw [ite_eq_right (by omega)]
    refine ⟨hspec.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (by have := mem_range.mp hi; omega)),
      hspec.2.1.trans (Finset.sum_congr rfl fun i hi => by dsimp only; rw [hlo_eq i (by have := mem_range.mp hi; omega)]),
      hspec.2.2.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (mem_range.mp hi)),
      hspec.2.2.2.1.trans (Finset.sum_congr rfl fun i hi => by dsimp only; rw [hlo_eq i (mem_range.mp hi)]),
      hspec.2.2.2.2.1.trans (word_congr fun t ht => hlo_eq _ (by
        have h16 : 16 ≤ jloQ (shOf sp k) := by unfold jloQ jlo0Const; interval_cases (shOf sp k) <;> decide
        have hst8 : sp.st0 >>> shOf sp k ≤ 8 := hst_le8 k hk2 hk7
        omega)),
      hspec.2.2.2.2.2.1,
      fun ch hch => (hspec.2.2.2.2.2.2.1 ch hch).trans (word_congr fun u _ => by
        dsimp only [gTruncK, cntK]
        exact congrArg (fun idx => if idx ≤ jhiQ (shOf sp k) then countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) idx else 0) (by ring)),
      fun i => by
        dsimp [gTruncK, cntK]; split_ifs with hi
        · by_cases hge : k * origQ (shOf sp k) ≤ i
          · simpa only [show k * origQ (shOf sp k) + (i - k * origQ (shOf sp k)) = i by omega] using
              hbd (i - k * origQ (shOf sp k)) (by rw [hlenK]; omega)
          · rw [countQ_zero_below (by omega)]; exact Nat.two_pow_pos _
        · exact Nat.two_pow_pos _⟩
  intro a x ha hacop hxlo hxhi
  obtain ⟨c, hc, hca⟩ := sv_elem_surj hsv a ha hacop
  rw [← hca, hsv.2.2.2.1]
  obtain ⟨hlo_k, hhi_k⟩ := checkOneClass_sound hsv hwheel hst_le8 hLog hkcs_len hkcs_v h1len h1get
    ⟨he2.2.1, he2.2.2.1, he3.2.1, he3.2.2.1, he4.2.1, he4.2.2.1,
     he5.2.1, he5.2.2.1, he6.2.1, he6.2.2.1, he7.2.1, he7.2.2.1⟩
    hc (h1spec c hc).2
    (fun k w ls hcases => by
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hK_mk (by decide) (by decide) c hc he2
      · exact hK_mk (by decide) (by decide) c hc he3
      · exact hK_mk (by decide) (by decide) c hc he4
      · exact hK_mk (by decide) (by decide) c hc he5
      · exact hK_mk (by decide) (by decide) c hc he6
      · exact hK_mk (by decide) (by decide) c hc he7)
    (hcls c hc)
  let xOf := fun r => MicroGrid.node0 (jlo0Const + sp.st0 * r)
  have hmono_x : ∀ r, r + 1 < nKnotsOf sp.st0 → xOf r ≤ xOf (r + 1) := fun r hr => by
    let ch := (r + 1) / KW; let u := (r + 1) % KW
    have hch : ch < nChunkW sp.st0 := by dsimp [ch]; unfold nChunkW KW; omega
    have hkv := hkcs_v ch hch
    have hru : KW * ch + u = r + 1 := Nat.div_add_mod (r + 1) KW
    have hu : u < (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩).validCnt := by
      rw [hkv.1]; exact lt_min (by omega) (Nat.mod_lt _ (by decide))
    have hm := (hkv.2.2.2.2.2.2.2 u hu).1; dsimp only at hm
    rw [hru, ite_eq_right (by omega), Nat.add_sub_cancel] at hm; exact hm
  have hx0_le : xOf 0 ≤ x := by dsimp [xOf]; simpa using kKnotAnchor.down.2.1.trans hxlo
  have hphi_pos : (0 : ℝ) < (sp.phi : ℝ) := by exact_mod_cast sv_phi_pos hsv
  have hN_ge2 : 2 ≤ nKnotsOf sp.st0 := by
    unfold nKnotsOf jhi0Const jlo0Const; rcases hst0 with h | h | h | h | h | h <;> rw [h] <;> decide
  have hex : ∃ r, r < nKnotsOf sp.st0 ∧ x ≤ xOf r := ⟨nKnotsOf sp.st0 - 1, by omega, hxhi.trans hXHI⟩
  classical
  let r := Nat.find hex
  obtain ⟨hr_lt, hx_le_r⟩ := Nat.find_spec hex
  by_cases hr0 : r = 0
  · have hxeq : x = xOf 0 := le_antisymm (hr0 ▸ hx_le_r) hx0_le
    rw [hxeq]
    have h01 : xOf 0 ≤ xOf 1 := hmono_x 0 (by omega)
    have hL := hlo_k 0 (by omega)
    have hU := (psiMod_mono sp.q (elemIdx sp c) h01).trans (hhi_k 1 le_rfl (by omega))
    have hdiv_le : (xOf 0 : ℝ) / (sp.phi : ℝ) ≤ (xOf 1 : ℝ) / (sp.phi : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h01) hphi_pos.le
    simp only [Nat.sub_self] at hU
    exact abs_le.mpr ⟨by linarith only [hL, hdiv_le], by linarith only [hU]⟩
  · have hrm1_lt : xOf (r - 1) < x := by
      by_contra! hge; exact Nat.find_min hex (show r - 1 < r by omega) ⟨by omega, hge⟩
    have hL1 := (hlo_k (r - 1) (by omega)).trans (psiMod_mono sp.q (elemIdx sp c) hrm1_lt.le)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hL1
    have hU1 := (psiMod_mono sp.q (elemIdx sp c) hx_le_r).trans (hhi_k r (by omega) hr_lt)
    have hsq_le : √(xOf (r - 1) : ℝ) ≤ √(x : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hrm1_lt.le)
    have hd_lo : (x : ℝ) / (sp.phi : ℝ) ≤ (xOf r : ℝ) / (sp.phi : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hx_le_r) hphi_pos.le
    have hd_hi : (xOf (r - 1) : ℝ) / (sp.phi : ℝ) ≤ (x : ℝ) / (sp.phi : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrm1_lt.le) hphi_pos.le
    exact abs_le.mpr ⟨by linarith only [hL1, hsq_le, hd_lo], by linarith only [hU1, hsq_le, hd_hi]⟩


theorem uTail_summarizeTail (st0 k sh w Hk : ℕ) :
    uTail st0 sh w (summarizeTail st0 k sh w Hk) = summarizeLevel st0 k sh w Hk := by
  unfold summarizeTail summarizeLevel
  split_ifs <;> rfl

theorem lookupTail_mem {st0 sh w k : ℕ} {rs : List (ℕ × List (List ℕ))} {out : List LevelSum}
    (h : lookupTail st0 sh w k (rs.map fun p => [p.1] :: p.2) = some out) :
    ∃ xs, (k, xs) ∈ rs ∧ out = xs.map (uTail st0 sh w) := by
  induction rs with
  | nil => simp [lookupTail] at h
  | cons p tl ih =>
    simp only [List.map_cons, lookupTail] at h
    split_ifs at h with he
    · cases h; subst he; exact ⟨p.2, List.mem_cons_self .., rfl⟩
    · obtain ⟨xs, hm, ho⟩ := ih h; exact ⟨xs, List.mem_cons_of_mem _ hm, ho⟩


theorem lvlBatchOk_of_tail {sp : ModSpec} (hsv : SpecValid sp)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBitsOf sp r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 4) (hw16 : 16 ≤ w) (hw20 : w ≤ 20)
    (hks_ok : ∀ t ∈ ks, 2 ≤ t ∧ t ≤ (if sh = 0 then 4 else 7) ∧ shOf sp t = sh ∧ ub sh t ≤ w)
    (hinc1 : inc1 = true → sh = sp.shMin)
    {packed : List (List (List ℕ))} (hp : packed = runBatchTail sp rows sh w ks inc1)
    {k : ℕ} (hsome : (lookupTail sp.st0 sh w k packed).isSome = true) :
    LvlBatchOk sp k w ((lookupTail sp.st0 sh w k packed).getD []) := by
  cases hl : lookupTail sp.st0 sh w k packed with
  | none => simp [hl] at hsome
  | some l =>
    simp only [Option.getD_some]
    rw [hp] at hl
    obtain ⟨xs, hmem, rfl⟩ := lookupTail_mem hl
    have he := evalModBatch_sound hsv hmono hlen hrows hub hsh_ge hsh3 hw16 hw20 hks_ok hinc1
      (summarizeTail sp.st0) k xs hmem
    obtain ⟨_, _, hsheq, hll, hw1, hw2, hget⟩ := he
    refine ⟨by simp [hll], hw1, hw2, fun c hc => ?_⟩
    obtain ⟨hg, hbd⟩ := hget c hc
    rw [← hsheq] at hg hbd
    refine ⟨?_, hbd⟩
    rw [List.getD_eq_getElem _ _ (by simp [hll]; exact hc), List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by omega)] at hg
    rw [hg, ← hsheq, uTail_summarizeTail]


theorem verifyModAuto_sound {sp : ModSpec} (hsv : SpecValid sp)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    (hst_le8 : ∀ k, 2 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8)
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    {w1 w2 w3 w4 w5 w6 w7 : ℕ} {l1 l2 l3 l4 l5 l6 l7 : List LevelSum}
    (he1 : LvlBatchOk sp 1 w1 l1) (he2 : LvlBatchOk sp 2 w2 l2)
    (he3 : LvlBatchOk sp 3 w3 l3) (he4 : LvlBatchOk sp 4 w4 l4)
    (he5 : LvlBatchOk sp 5 w5 l5) (he6 : LvlBatchOk sp 6 w6 l6)
    (he7 : LvlBatchOk sp 7 w7 l7)
    (hranges : ∀ c < sp.phi, ∃ lo cnt, lo ≤ c ∧ c < lo + cnt ∧
      checkClassRangeAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo cnt = true) :
    ∀ a x : ℕ, a < sp.q → a.Coprime sp.q → XLO ≤ x → x ≤ XHI →
      |psiMod x sp.q a - (x : ℝ) / (sp.q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have hphi_pos := sv_phi_pos hsv
  obtain ⟨lo0, cnt0, _, _, hr0⟩ := hranges 0 hphi_pos
  unfold checkClassRangeAuto at hr0
  cases hkcs : buildKnotChunks sp.st0 with
  | none => simp [hkcs] at hr0
  | some kcs =>
    refine verifyModSplit_sound hsv hwheel hst_le8 hLog hkcs he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
    obtain ⟨lo, cnt, hlo, hhi, hrc⟩ := hranges c hc
    unfold checkClassRangeAuto at hrc; rw [hkcs] at hrc
    exact checkClassRange_sound hrc c hlo hhi


theorem runC2TailHalfH1_eq (sp : ModSpec) (rows : List (List ℕ)) (sh w : ℕ) (ks : List ℕ)
    (isOdd inc1 : Bool) :
    runC2TailHalfH1 sp (FastUnpack.buildAllH1Fast sp rows sh w) sh w ks isOdd inc1 =
      runC2TailHalf sp rows sh w ks isOdd inc1 := rfl

theorem word_butterfly {W M : ℕ} {e o b x : ℕ → ℕ}
    (hrel : ∀ i < M, e i + o i = b i + 2 * x i) :
    (word (2 ^ W) M e + word (2 ^ W) M o - word (2 ^ W) M b) >>> 1 = word (2 ^ W) M x := by
  have hsum : word (2 ^ W) M e + word (2 ^ W) M o = word (2 ^ W) M b + 2 * word (2 ^ W) M x := by
    rw [word_add, word_mul_left, word_add]; exact word_congr hrel
  rw [hsum, Nat.add_sub_cancel_left, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by decide)]


theorem tail_geom_ok {st k sh : ℕ} (hsh : sh ≤ 4) (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (hst1 : 1 ≤ st) (hst8 : st ≤ 8) :
    k * origQ sh + k ≤ jloQ sh - st + 1 ∧
    jloQ sh - st + 1 ≤ k * origQ sh + lenK sh k ∧
    jloQ sh - st + 1 - k - k * origQ sh ≤ 12071936 := by
  interval_cases sh <;> interval_cases k <;> (
    dsimp [origQ, jloQ, lenK, jhiQ, jlo0Const, jhi0Const, baseOrigin]; omega)

theorem tail_pad_ok {st0 k sh : ℕ}
    (hst0 : st0 = 2 ∨ st0 = 4 ∨ st0 = 8 ∨ st0 = 16 ∨ st0 = 32 ∨ st0 = 64)
    (hsh : sh ≤ 4) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst1 : 1 ≤ st0 >>> sh) (hst8 : st0 >>> sh ≤ 8) :
    lenK sh k - (jloQ sh - (st0 >>> sh) + 1 - k - k * origQ sh) - k ≤
      nChunkW st0 * ((st0 >>> sh) * KW) := by
  rcases hst0 with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases sh <;> (
    dsimp [nChunkW, nKnotsOf, KW] at *; try omega) <;>
    interval_cases k <;> (
      dsimp [origQ, jloQ, lenK, jhiQ, jlo0Const, jhi0Const, baseOrigin]; omega)


theorem summarizeTail_eval {st0 k sh w : ℕ} (hw16 : 16 ≤ w) (hsh : sh ≤ 4)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst1 : 1 ≤ st0 >>> sh) (hst8 : st0 >>> sh ≤ 8)
    (f : ℕ → ℕ) (hf : ∀ s < lenK sh k, f s < 2 ^ w) :
    let st := st0 >>> sh
    let sLoU := jloQ sh - st + 1
    let sLoL := sLoU - k
    let sOff := k * origQ sh
    let pre := sLoL - sOff
    summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) f) =
      [∑ i ∈ range pre, f i,
       sOff * (∑ i ∈ range pre, f i) + ∑ i ∈ range pre, i * f i,
       (∑ i ∈ range pre, f i) + ∑ t ∈ range k, f (pre + t),
       (sOff * (∑ i ∈ range pre, f i) + ∑ i ∈ range pre, i * f i) + ∑ t ∈ range k, (sLoL + t) * f (pre + t),
       word (2 ^ w) k (fun t => f (pre + t)),
       word (2 ^ w) (lenK sh k - pre - k) (fun t => f (pre + k + t))] := by
  have hg := tail_geom_ok hsh hk2 hk6 hst1 hst8
  set st := st0 >>> sh; set sLoU := jloQ sh - st + 1; set sLoL := sLoU - k
  set sOff := k * origQ sh; set pre := sLoL - sOff
  have hs1 := word_split (2 ^ w) (lenK sh k) pre (by omega) (f := f)
  have hlt1 : word (2 ^ w) pre f < 2 ^ (w * pre) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun i hi => hf i (by omega)
  have hPre : word (2 ^ w) (lenK sh k) f &&& (((1 : ℕ) <<< (w * pre)) - 1) = word (2 ^ w) pre f := by
    rw [hs1, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
  have hAft : word (2 ^ w) (lenK sh k) f >>> (w * pre) = word (2 ^ w) (lenK sh k - pre) (fun t => f (pre + t)) := by
    rw [hs1, Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt1, zero_add]
  have hs2 := word_split (2 ^ w) (lenK sh k - pre) k (by omega) (f := fun t => f (pre + t))
  have hlt2 : word (2 ^ w) k (fun t => f (pre + t)) < 2 ^ (w * k) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun t ht => hf _ (by omega)
  have hPk : word (2 ^ w) (lenK sh k - pre) (fun t => f (pre + t)) &&& (((1 : ℕ) <<< (w * k)) - 1) =
      word (2 ^ w) k (fun t => f (pre + t)) := by
    rw [hs2, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
  have hTl : word (2 ^ w) (lenK sh k - pre) (fun t => f (pre + t)) >>> (w * k) =
      word (2 ^ w) (lenK sh k - pre - k) (fun t => f (pre + k + t)) := by
    rw [hs2, Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt2, zero_add]
    exact word_congr fun t _ => by simp only [Nat.add_assoc]
  have hsw := sumAndWeighted4W_word hw16 (hg.2.2.trans (by decide)) f (fun i hi => hf i (by omega))
  have hsm := sumSmallLanes_spec w k sLoL (fun t => f (pre + t)) (fun t ht => hf _ (by omega))
  unfold summarizeTail; simp only [show k ≠ 1 by omega, hk6, ↓reduceIte]
  rw [hPre, hAft, hPk, hTl, hsw.1, hsw.2, hsm.1, hsm.2]


theorem tailBiasRow_eq {st0 k sh w : ℕ} (hw16 : 16 ≤ w) (hsh : sh ≤ 4)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst : st0 >>> sh ≤ 8) (hstp : 1 ≤ st0 >>> sh) :
    tailBiasRow st0 k sh w = summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun _ => 2 ^ (w - 1))) := by
  set B := 2 ^ (w - 1)
  have hBlt : B < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun _ => B) (fun _ _ => hBlt)]
  set st := st0 >>> sh; set sLoU := jloQ sh - st + 1; set sLoL := sLoU - k
  set sOff := k * origQ sh; set pre := sLoL - sOff
  have hs1 : ∑ _i ∈ range pre, B = B * pre := by simp [mul_comm]
  have hs2 : ∑ i ∈ range pre, i * B = B * (pre * (pre - 1) / 2) := by
    rw [← Finset.sum_mul, Finset.sum_range_id, mul_comm]
  have hs3 : ∑ _t ∈ range k, B = B * k := by simp [mul_comm]
  have hs4 : ∑ t ∈ range k, (sLoL + t) * B = B * (k * sLoL + k * (k - 1) / 2) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, Finset.sum_range_id, mul_comm]
  unfold tailBiasRow; dsimp only
  rw [Nat.one_shiftLeft, hs1, hs2, hs3, hs4,
      repW_eq w k B (by omega), repW_eq w (lenK sh k - pre - k) B (by omega)]


theorem combC2Row_6 (isHi : Bool) (b0 b1 b2 b3 b4 b5 e0 e1 e2 e3 e4 e5 o0 o1 o2 o3 o4 o5 : ℕ) :
    combC2Row isHi [b0, b1, b2, b3, b4, b5] [e0, e1, e2, e3, e4, e5] [o0, o1, o2, o3, o4, o5] =
      let g := fun b e o => if isHi then (e + b - o) >>> 1 else (e + o - b) >>> 1
      [g b0 e0 o0, g b1 e1 o1, g b2 e2 o2, g b3 e3 o3, g b4 e4 o4, g b5 e5 o5] := by
  unfold combC2Row; rfl


theorem summarizeTail_butterfly {st0 k sh w : ℕ} (hw16 : 16 ≤ w) (hsh : sh ≤ 4)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst : st0 >>> sh ≤ 8) (hstp : 1 ≤ st0 >>> sh)
    {fa fb : ℕ → ℕ}
    (ha : ∀ s < lenK sh k, fa s < 2 ^ (w - 1))
    (hb : ∀ s < lenK sh k, fb s < 2 ^ (w - 1)) (isHi : Bool) :
    let B := 2 ^ (w - 1)
    combC2Row isHi
      (summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun _ => B)))
      (summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun s => fa s + fb s)))
      (summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun s => B + fa s - fb s))) =
    summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (if isHi then fb else fa)) := by
  have h2w : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    have : 2 ^ w = 2 ^ (w - 1 + 1) := by congr 1; omega
    rw [this, pow_succ]; ring
  set B := 2 ^ (w - 1)
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hg := tail_geom_ok hsh hk2 hk6 hstp hst
  set st := st0 >>> sh; set sLoU := jloQ sh - st + 1; set sLoL := sLoU - k
  set sOff := k * origQ sh; set pre := sLoL - sOff
  dsimp only
  rw [summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun _ => B) (fun _ _ => by omega),
      summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun s => fa s + fb s) (fun s hs => by have := ha s hs; have := hb s hs; omega),
      summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun s => B + fa s - fb s) (fun s hs => by have := ha s hs; have := hb s hs; omega),
      summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (if isHi then fb else fa) (fun s hs => by
        cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := ha s hs; omega
        · have := hb s hs; omega)]
  rw [combC2Row_6]
  have hlin : ∀ (n : ℕ) (wt : ℕ → ℕ) (off : ℕ), off + n ≤ lenK sh k →
      (if isHi then (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + (∑ i ∈ range n, wt i * B) -
          ∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))
       else (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + (∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) -
          ∑ i ∈ range n, wt i * B) = 2 * ∑ i ∈ range n, wt i * (if isHi then fb else fa) (off + i) := by
    intro n wt off hoff
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have heq : (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) +
          (∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) =
          (∑ i ∈ range n, wt i * B) + 2 * ∑ i ∈ range n, wt i * fa (off + i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => by
          have := hb (off + i) (by have := mem_range.mp hi; omega)
          zify [show fb (off + i) ≤ B + fa (off + i) by omega]; ring
      omega
    · have heq : (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) +
          (∑ i ∈ range n, wt i * B) =
          (∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) + 2 * ∑ i ∈ range n, wt i * fb (off + i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => by
          have := hb (off + i) (by have := mem_range.mp hi; omega)
          zify [show fb (off + i) ≤ B + fa (off + i) by omega]; ring
      omega
  have hc1 := hlin pre (fun _ => 1) 0 (by omega); simp only [one_mul, zero_add] at hc1
  have hw1 := hlin pre id 0 (by omega); simp only [id_eq, zero_add] at hw1
  have hc2 := hlin k (fun _ => 1) pre (by omega); simp only [one_mul] at hc2
  have hw2 := hlin k (fun t => sLoL + t) pre (by omega)
  have hle_b : ∀ (n : ℕ) (wt : ℕ → ℕ) (off : ℕ), off + n ≤ lenK sh k →
      (if isHi then ∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i)) ≤
          (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + ∑ i ∈ range n, wt i * B
       else ∑ i ∈ range n, wt i * B ≤
          (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + ∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) := by
    intro n wt off hoff; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro i hi;
       have := hb (off + i) (by have := mem_range.mp hi; omega);
       zify [show fb (off + i) ≤ B + fa (off + i) by omega]; nlinarith)
  have lb1 := hle_b pre (fun _ => 1) 0 (by omega); simp only [one_mul, zero_add] at lb1
  have lbw1 := hle_b pre id 0 (by omega); simp only [id_eq, zero_add] at lbw1
  have lb2 := hle_b k (fun _ => 1) pre (by omega); simp only [one_mul] at lb2
  have lbw2 := hle_b k (fun t => sLoL + t) pre (by omega)
  dsimp only; simp only [List.cons.injEq, and_true]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have hp_r : jloQ sh - st0 >>> sh + 1 - k - k * origQ sh = pre := rfl
  have hsl_r : jloQ sh - st0 >>> sh + 1 - k = sLoL := rfl
  have hso_r : k * origQ sh = sOff := rfl
  have hdiv2 : ∀ {p q r : ℕ}, p = q + 2 * r → (p - q) >>> 1 = r := fun h => by
    rw [h, Nat.add_sub_cancel_left, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 lb1 ⊢ <;> exact hdiv2 (by omega)
  · rw [hp_r, hso_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hw1 lb1 lbw1 ⊢ <;>
      (have hc' : _ := Nat.eq_add_of_sub_eq lb1 hc1;
       have hw' : _ := Nat.eq_add_of_sub_eq lbw1 hw1;
       have hm := congrArg (sOff * ·) hc';
       simp only [Nat.mul_add, Nat.mul_left_comm sOff 2] at hm;
       exact hdiv2 (by omega))
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 lb1 lb2 ⊢ <;> exact hdiv2 (by omega)
  · rw [hp_r, hsl_r, hso_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hw1 hw2 lb1 lbw1 lbw2 ⊢ <;>
      (have hc' : _ := Nat.eq_add_of_sub_eq lb1 hc1;
       have hw' : _ := Nat.eq_add_of_sub_eq lbw1 hw1;
       have hw2' : _ := Nat.eq_add_of_sub_eq lbw2 hw2;
       have hm := congrArg (sOff * ·) hc';
       simp only [Nat.mul_add, Nat.mul_left_comm sOff 2] at hm;
       exact hdiv2 (by omega))
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact word_butterfly fun t ht => by have := hb (pre + t) (by omega); omega
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact word_butterfly fun t ht => by have := hb (pre + k + t) (by omega); omega


theorem repackSmall_word (wFrom wTo : ℕ) (hle : wTo ≤ wFrom) :
    ∀ (k : ℕ) (f : ℕ → ℕ), (∀ t < k, f t < 2 ^ wTo) →
      repackSmall wFrom wTo k (word (2 ^ wFrom) k f) = word (2 ^ wTo) k f
  | 0, _, _ => by simp [repackSmall, word]
  | k + 1, f, hf => by
    have hf0 : f 0 < 2 ^ wFrom := (hf 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hle)
    rw [word_split (2 ^ wFrom) (k + 1) 1 (by omega), word_split (2 ^ wTo) (k + 1) 1 (by omega)]
    simp only [Nat.add_sub_cancel, pow_one]
    have h0a : word (2 ^ wFrom) 1 f = f 0 := by unfold word; simp
    have h0b : word (2 ^ wTo) 1 f = f 0 := by unfold word; simp
    rw [h0a, h0b]; unfold repackSmall
    have hlo : (f 0 + 2 ^ wFrom * word (2 ^ wFrom) k (fun r => f (1 + r))) &&& (((1 : ℕ) <<< wTo) - 1) = f 0 := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hle
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
    have hhi : (f 0 + 2 ^ wFrom * word (2 ^ wFrom) k (fun r => f (1 + r))) >>> wFrom =
        word (2 ^ wFrom) k (fun r => f (1 + r)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hf0, zero_add]
    rw [hlo, hhi, repackSmall_word wFrom wTo hle k (fun r => f (1 + r)) (fun r hr => hf (1 + r) (by omega)),
        Nat.shiftLeft_eq, mul_comm (2 ^ wTo)]


theorem splitRaw_repack (w wOut d M : ℕ) (hwO : 0 < wOut) (hle : wOut ≤ w)
    (hM : M = 2 ^ d) (hd : 0 < d) :
    ∀ (fuel n : ℕ) (f : ℕ → ℕ), n ≤ 2 ^ fuel → (∀ i < n * M, f i < 2 ^ wOut) →
      (splitRaw (w * M) fuel n (word (2 ^ w) (n * M) f)).map
        (compactWithMasks w wOut 0 (mkCompactMasks w wOut M 0 d)) =
      splitRaw (wOut * M) fuel n (word (2 ^ wOut) (n * M) f)
  | 0, n, f, hn, hf => by
    simp only [pow_zero] at hn; unfold splitRaw
    by_cases h0 : n = 0
    · simp [h0]
    · have h1 : n = 1 := by omega
      subst h1; simp only [one_mul] at hf ⊢
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hbw : word (2 ^ w) M f < 2 ^ (w * M) := by
        rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hle)
      have hbo : word (2 ^ wOut) M f < 2 ^ (wOut * M) := by
        rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos wOut) hf
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbw,
          Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbo,
          hM, compactWithMasks_zero]
      exact compactN_word hwO hle hd f (fun i hi => hf i (hM ▸ hi))
  | fuel + 1, n, f, hn, hf => by
    unfold splitRaw
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · subst h1; simp only [one_mul] at hf ⊢
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        have hbw : word (2 ^ w) M f < 2 ^ (w * M) := by
          rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hle)
        have hbo : word (2 ^ wOut) M f < 2 ^ (wOut * M) := by
          rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos wOut) hf
        rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbw,
            Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbo,
            hM, compactWithMasks_zero]
        exact compactN_word hwO hle hd f (fun i hi => hf i (hM ▸ hi))
      · simp only [h0, h1, ↓reduceIte, List.map_append]
        set h := n / 2
        have hhm : h * M ≤ n * M := Nat.mul_le_mul_right M (Nat.div_le_self n 2)
        have hsp : ∀ (W : ℕ) (hfW : ∀ i < n * M, f i < 2 ^ W),
            word (2 ^ W) (n * M) f &&& (((1 : ℕ) <<< (W * M * h)) - 1) = word (2 ^ W) (h * M) f ∧
            word (2 ^ W) (n * M) f >>> (W * M * h) = word (2 ^ W) ((n - h) * M) (fun r => f (h * M + r)) := by
          intro W hfW
          have hws := word_split (2 ^ W) (n * M) (h * M) hhm (f := f)
          have hlt : word (2 ^ W) (h * M) f < 2 ^ (W * (h * M)) := by
            rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos W) fun i hi => hfW i (lt_of_lt_of_le hi hhm)
          rw [show W * M * h = W * (h * M) by ring, hws, show n * M - h * M = (n - h) * M from (Nat.sub_mul ..).symm,
              Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]
          exact ⟨rfl, rfl⟩
        have s1 := hsp w (fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hle))
        have s2 := hsp wOut hf
        rw [s1.1, s1.2, s2.1, s2.2]; rw [pow_succ] at hn
        rw [splitRaw_repack w wOut d M hwO hle hM hd fuel h f (by omega) (fun i hi => hf i (lt_of_lt_of_le hi hhm)),
            splitRaw_repack w wOut d M hwO hle hM hd fuel (n - h) (fun r => f (h * M + r)) (by omega)
              (fun r hr => hf _ (by rw [Nat.sub_mul] at hr; omega))]


end
end Stream
end F260
