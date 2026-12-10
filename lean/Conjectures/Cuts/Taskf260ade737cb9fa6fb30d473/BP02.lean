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
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP01

open scoped BigOperators
noncomputable section

namespace F260
namespace WheelCert
open Finset PackedWord
theorem wheel_W9_23 : ErrorBound W9 23 (rhoQ 23) (214 / 10) := by
  have hb := errorBound_of_certSpec (w := 690690) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW6_23_spec (by decide) (by decide) hi hj) kCertSpec_23
  have hl := lift_690690_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((5760 : ℕ) : ℝ) / ((690690 : ℕ) : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) = rhoQ 23 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 23 ∣ W9), show (23 : ℕ).totient = 22 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)


theorem wheel_W9_19 : ErrorBound W9 19 (rhoQ 19) (239 / 10) := by
  have hb := errorBound_of_certSpec (w := 570570) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW6_19_spec (by decide) (by decide) hi hj) kCertSpec_19
  have hl := lift_570570_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((5760 : ℕ) : ℝ) / ((570570 : ℕ) : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (23 : ℝ)) = rhoQ 19 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 19 ∣ W9), show (19 : ℕ).totient = 18 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)


theorem wheel_W9_17 : ErrorBound W9 17 (rhoQ 17) (213 / 10) := by
  have hb := errorBound_of_certAll (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCert17.down
  have hl := lift_510510_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((5760 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = rhoQ 17 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 17 ∣ W9), show (17 : ℕ).totient = 16 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)


theorem wheel_W9_13 : ErrorBound W9 13 (rhoQ 13) (188 / 10) := by
  have hb := errorBound_of_certAll (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCert13.down
  have hl := lift_510510_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((7680 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = rhoQ 13 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 13 ∣ W9), show (13 : ℕ).totient = 12 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)


theorem wheel_W9_11 : ErrorBound W9 11 (rhoQ 11) (198 / 10) := by
  have hb := errorBound_of_certAll (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCert11.down
  have hl := lift_510510_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((9216 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = rhoQ 11 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 11 ∣ W9), show (11 : ℕ).totient = 10 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)


theorem wheel_W9_7 : ErrorBound W9 7 (rhoQ 7) (235 / 10) := by
  have hb := errorBound_of_certAll (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCert7.down
  have hl := lift_510510_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((15360 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = rhoQ 7 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 7 ∣ W9), show (7 : ℕ).totient = 6 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)


theorem wheel_W9_5 : ErrorBound W9 5 (rhoQ 5) (176 / 10) := by
  have hb := errorBound_of_certAll (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCert5.down
  have hl := lift_510510_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((23040 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = rhoQ 5 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 5 ∣ W9), show (5 : ℕ).totient = 4 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)


theorem wheel_W9_3 : ErrorBound W9 3 (rhoQ 3) (178 / 10) := by
  have hb := errorBound_of_certAll (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCert3.down
  have hl := lift_510510_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hd : (((46080 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = rhoQ 3 := by
    unfold rhoQ
    rw [rhoDenN_dvd (by decide : 3 ∣ W9), show (3 : ℕ).totient = 2 from by decide]
    norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

end WheelCert
end F260

namespace F260
namespace HistSieve
noncomputable section
open Finset PackedWord
theorem repWAux_eq (L v f : ℕ) : ∀ G, G < 2 ^ f → repWAux L v f G = word (2 ^ L) G (fun _ => v) := by
  induction f with
  | zero =>
    intro G hG; have h0 : G = 0 := by omega
    subst h0; unfold repWAux word; simp
  | succ f ih =>
    intro G hG
    unfold repWAux
    split_ifs with h0 hmod
    · subst h0; unfold word; simp
    · have hh : G / 2 < 2 ^ f := by rw [pow_succ'] at hG; omega
      dsimp only
      rw [ih (G / 2) hh, Nat.shiftLeft_eq, mul_comm _ (2 ^ _), pow_mul]
      have hsp := word_split_pw (2 ^ L) G (G / 2) (Nat.div_le_self G 2) (fun _ => v)
      have hsub : G - G / 2 = G / 2 := by omega
      rw [hsub] at hsp; exact hsp.symm
    · have hh : G / 2 < 2 ^ f := by rw [pow_succ'] at hG; omega
      dsimp only
      rw [ih (G / 2) hh, Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ (L * (G / 2))),
        mul_comm v (2 ^ (L * (G - 1))), pow_mul, pow_mul]
      have hsp := word_split_pw (2 ^ L) (G - 1) (G / 2) (by omega) (fun _ => v)
      have hsub : G - 1 - G / 2 = G / 2 := by omega
      rw [hsub] at hsp; rw [← hsp]
      have hG1 : G = (G - 1) + 1 := by omega
      conv_rhs => rw [hG1]; unfold word; rw [Finset.sum_range_succ]
      unfold word; rw [mul_comm v]


theorem repW_eq (L G v : ℕ) (_hL : 0 < L) : repW L G v = word (2 ^ L) G (fun _ => v) := by
  unfold repW
  apply repWAux_eq
  by_cases h0 : G = 0
  · subst h0; decide
  · exact (Nat.log2_lt h0).mp (Nat.lt_succ_self G.log2)

theorem repW_bit (L G v bl j : ℕ) (hL : 0 < L) (hv : v < 2 ^ L) (hb : bl < G) (hj : j < L) :
    (repW L G v).testBit (L * bl + j) = v.testBit j := by
  rw [repW_eq L G v hL, word_testBit (fun _ _ => hv) hb hj]


theorem cstep_sound {S w G h x : ℕ} (f : ℕ → ℕ) (hw : 0 < w) (hS : w ≤ S) (hh : 0 < h)
    (old : Layout S w (2 * G) h x f) : Layout S w G (2 * h) (cstep S w h G x) f := by
  let L := 2 * S * h
  let k := w * h
  let low := 2 ^ k - 1
  have hL : 0 < L := by dsimp [L]; exact Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh
  have hk : 2 * k ≤ L := by dsimp [k, L]; nlinarith
  have hpos := Nat.two_pow_pos k
  have lv : low < 2 ^ L := by
    dsimp [low]
    exact (Nat.sub_lt hpos one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv : (low <<< k) < 2 ^ L := by
    rw [Nat.shiftLeft_eq]
    have : low * 2 ^ k < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by dsimp [low]; omega) hpos
    rw [← pow_add] at this
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have spread : repW L G low <<< k = repW L G (low <<< k) := by
    rw [repW_eq L G low hL, repW_eq L G (low <<< k) hL, word_left]
  intro bl hb i hi j hj
  have pos : S * (2 * h) * bl + w * i + j = L * bl + (w * i + j) := by dsimp [L]; ring
  have ij : w * i + j < L := by
    have : w * i + j < w * (2 * h) := by nlinarith
    dsimp [L]; nlinarith
  change ((x &&& repW L G (((1 : ℕ) <<< k) - 1)) ||| ((x >>> ((S - w) * h)) &&&
    (repW L G (((1 : ℕ) <<< k) - 1) <<< k))).testBit _ = _
  rw [Nat.one_shiftLeft]
  change ((x &&& repW L G low) ||| ((x >>> ((S - w) * h)) &&& (repW L G low <<< k))).testBit _ = _
  rw [pos, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, spread,
    repW_bit _ _ _ _ _ hL hv hb ij, repW_bit _ _ _ _ _ hL lv hb ij, Nat.testBit_shiftLeft]
  by_cases ci : i < h
  · have ji : w * i + j < k := by dsimp [k]; nlinarith
    simp only [low, Nat.testBit_two_pow_sub_one, ji, decide_true, Bool.and_true,
      Nat.not_le.mpr ji, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
    have o := old (2 * bl) (by omega) i ci j hj
    rw [show bl * (2 * h) + i = 2 * bl * h + i by ring]
    rw [← o]; congr 1; dsimp [L]; ring
  · obtain ⟨l, rfl⟩ : ∃ l, i = h + l := ⟨i - h, by omega⟩
    have hl : l < h := by omega
    have jlo : k ≤ w * (h + l) + j := by dsimp [k]; nlinarith
    have jhi : w * (h + l) + j - k < k := by
      have : w * l + j < w * h := by nlinarith
      dsimp [k]; rw [show w * (h + l) + j - w * h = w * l + j by rw [mul_add]; omega]; exact this
    have nlt : ¬(w * (h + l) + j < k) := by omega
    simp only [low, Nat.testBit_two_pow_sub_one, nlt, jhi, jlo, decide_true, decide_false,
      Bool.and_false, Bool.false_or, Bool.and_true]
    have o := old (2 * bl + 1) (by omega) l hl j hj
    rw [show bl * (2 * h) + (h + l) = (2 * bl + 1) * h + l by ring, ← o]
    congr 1
    have e1 : (S - w) * h + w * h = S * h := by
      rw [← add_mul, Nat.sub_add_cancel hS]
    dsimp [L]; nlinarith [e1]


theorem layout_all {S w n : ℕ} (hw : 0 < w) (hS : w ≤ S) (d x : ℕ) (f : ℕ → ℕ)
    (G : ℕ) (size : n = G * 2 ^ d) (initial : Layout S w n 1 x f) :
    Layout S w G (2 ^ d) (compactN S w n d x) f := by
  induction d generalizing G with
  | zero =>
    simp only [pow_zero, mul_one] at size
    subst size; exact initial
  | succ d ih =>
    have hG2 : n = (2 * G) * 2 ^ d := by rw [size, pow_succ]; ring
    have hdiv : n / 2 ^ (d + 1) = G := by
      rw [size, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [compactN, hdiv]
    have step := cstep_sound f hw hS (Nat.two_pow_pos d) (ih (2 * G) hG2)
    rwa [show 2 * 2 ^ d = 2 ^ (d + 1) by ring] at step


theorem compactN_word {S w d : ℕ} (hw : 0 < w) (hS : w ≤ S) (hd : 0 < d) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ d, f i < 2 ^ w) :
    compactN S w (2 ^ d) d (word (2 ^ S) (2 ^ d) f) = word (2 ^ w) (2 ^ d) f := by
  have hinit : Layout S w (2 ^ d) 1 (word (2 ^ S) (2 ^ d) f) f := by
    intro bl hb i hi j hj
    have hi0 : i = 0 := by omega
    subst hi0
    have hfS : ∀ k < 2 ^ d, f k < 2 ^ S := fun k hk =>
      (hf k hk).trans_le (Nat.pow_le_pow_right (by decide) hS)
    simpa [Nat.mul_one, Nat.mul_zero, Nat.add_zero] using word_testBit hfS hb (hj.trans_le hS)
  have hlay := layout_all hw hS d (word (2 ^ S) (2 ^ d) f) f 1 (by simp) hinit
  have hlt : compactN S w (2 ^ d) d (word (2 ^ S) (2 ^ d) f) < 2 ^ (w * 2 ^ d) := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hdiv : 2 ^ (d' + 1) / 2 ^ (d' + 1) = 1 := Nat.div_self (Nat.two_pow_pos _)
    rw [compactN, hdiv]
    have hmask : repW (2 * S * 2 ^ d') 1 ((1 <<< (w * 2 ^ d')) - 1) = 2 ^ (w * 2 ^ d') - 1 := by
      have hpos : 0 < 2 * S * 2 ^ d' :=
        Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) (Nat.two_pow_pos d')
      rw [repW_eq _ 1 _ hpos, Nat.one_shiftLeft]; simp [word]
    unfold cstep
    rw [hmask]
    have hm1 : 2 ^ (w * 2 ^ d') - 1 < 2 ^ (w * 2 ^ (d' + 1)) := by
      have h1 : 2 ^ (w * 2 ^ d') - 1 < 2 ^ (w * 2 ^ d') := Nat.sub_lt (Nat.two_pow_pos _) one_pos
      have hle : w * 2 ^ d' ≤ w * 2 ^ (d' + 1) :=
        Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide) (by omega))
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) hle)
    have hm2 : (2 ^ (w * 2 ^ d') - 1) <<< (w * 2 ^ d') < 2 ^ (w * 2 ^ (d' + 1)) := by
      rw [Nat.shiftLeft_eq, show w * 2 ^ (d' + 1) = w * 2 ^ d' + w * 2 ^ d' by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.two_pow_pos _)
    exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hm1) (Nat.and_lt_two_pow _ hm2)
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < w * 2 ^ d
  · let i := t / w
    let j := t % w
    have hi : i < 2 ^ d := (Nat.div_lt_iff_lt_mul hw).2 (by simpa [mul_comm] using ht)
    have hj : j < w := Nat.mod_lt t hw
    have eq : w * i + j = t := Nat.div_add_mod t w
    rw [← eq, word_testBit hf hi hj]
    have h0 := hlay 0 (by decide) i hi j hj
    simpa [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] using h0
  · rw [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      high_word f hf (by omega)]


theorem estep_sound {S w G h x : ℕ} (f : ℕ → ℕ) (hw : 0 < w) (hS : w ≤ S) (hh : 0 < h)
    (old : CleanLayout S w G (2 * h) x f) : CleanLayout S w (2 * G) h (estep S w h G x) f := by
  let L := 2 * S * h
  let k := w * h
  let low := 2 ^ k - 1
  have hL : 0 < L := by dsimp [L]; exact Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh
  have hL2 : L = 2 * (S * h) := by dsimp [L]; ring
  have hk : 2 * k ≤ L := by dsimp [k, L]; nlinarith
  have hkSh : k ≤ S * h := by dsimp [k]; exact Nat.mul_le_mul_right h hS
  have hSh : 0 < S * h := Nat.mul_pos (hw.trans_le hS) hh
  have hpos := Nat.two_pow_pos k
  have lv : low < 2 ^ L :=
    (Nat.sub_lt hpos one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm_lt : repW L G low < 2 ^ (L * G) := by
    rw [repW_eq L G low hL]; conv_rhs => rw [pow_mul]
    exact word_bound (2 ^ L) G _ (Nat.two_pow_pos L) (fun _ _ => lv)
  have hestep_bit : ∀ t, (estep S w h G x).testBit t =
      ((x.testBit t && (repW L G low).testBit t) ||
       (decide (S * h ≤ t) && (x.testBit (k + (t - S * h)) && (repW L G low).testBit (t - S * h)))) := by
    intro t
    unfold estep
    change ((x &&& repW L G ((1 <<< k) - 1)) ||| (((x >>> k) &&& repW L G ((1 <<< k) - 1)) <<< (S * h))).testBit t = _
    rw [Nat.one_shiftLeft]
    change ((x &&& repW L G low) ||| (((x >>> k) &&& repW L G low) <<< (S * h))).testBit t = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  have hrep_out : ∀ t, L * G ≤ t → (repW L G low).testBit t = false := fun t ht =>
    Nat.testBit_lt_two_pow (hm_lt.trans_le (Nat.pow_le_pow_right (by decide) ht))
  have hrep_in : ∀ b r, b < G → r < L → (repW L G low).testBit (L * b + r) = decide (r < k) := by
    intro b r hb hr
    rw [repW_bit L G low b r hL lv hb hr, Nat.testBit_two_pow_sub_one]
  refine ⟨?_, ?_, ?_⟩
  · intro bl hbl i hi j hj
    let t := S * h * bl + w * i + j
    have hij : w * i + j < k := by dsimp [k]; nlinarith
    rw [hestep_bit t]
    by_cases hev : bl % 2 = 0
    · let b := bl / 2
      have hb : b < G := by omega
      have hbl2 : bl = 2 * b := by omega
      have ht_eq : t = L * b + (w * i + j) := by dsimp [t, L]; rw [hbl2]; ring
      have h1 : (repW L G low).testBit t = true := by
        rw [ht_eq, hrep_in b (w * i + j) hb (by omega), decide_eq_true hij]
      have h2 : (decide (S * h ≤ t) && (x.testBit (k + (t - S * h)) && (repW L G low).testBit (t - S * h))) = false := by
        by_cases hge : S * h ≤ t
        · have hb1 : 1 ≤ b := by
            by_contra! hb0
            have : b = 0 := by omega
            rw [this, mul_zero, zero_add] at ht_eq; omega
          have hsub : t - S * h = L * (b - 1) + (S * h + (w * i + j)) := by
            have hb_mul : L * b = L * (b - 1) + 2 * (S * h) := by
              have hbe : b = (b - 1) + 1 := by omega
              conv_lhs => rw [hbe]
              rw [mul_add, mul_one, hL2]
            rw [ht_eq, hb_mul]; omega
          have hrep0 : (repW L G low).testBit (t - S * h) = false := by
            rw [hsub, hrep_in (b - 1) (S * h + (w * i + j)) (by omega) (by omega),
              decide_eq_false (by omega)]
          rw [hrep0, Bool.and_false, Bool.and_false]
        · rw [decide_eq_false hge, Bool.false_and]
      rw [h1, h2, Bool.and_true, Bool.or_false]
      have ho := old.1 b hb i (by omega) j hj
      have harg1 : S * (2 * h) * b + w * i + j = t := by rw [ht_eq]; dsimp [L]; ring
      have harg2 : b * (2 * h) + i = bl * h + i := by rw [hbl2]; ring
      rwa [harg1, harg2] at ho
    · let b := bl / 2
      have hb : b < G := by omega
      have hbl2 : bl = 2 * b + 1 := by omega
      have ht_eq : t = L * b + (S * h + (w * i + j)) := by dsimp [t, L]; rw [hbl2]; ring
      have h1 : (repW L G low).testBit t = false := by
        rw [ht_eq, hrep_in b (S * h + (w * i + j)) hb (by omega), decide_eq_false (by omega)]
      have hge : S * h ≤ t := by rw [ht_eq]; omega
      have hsub : t - S * h = L * b + (w * i + j) := by rw [ht_eq]; omega
      have h2 : (repW L G low).testBit (t - S * h) = true := by
        rw [hsub, hrep_in b (w * i + j) hb (by omega), decide_eq_true hij]
      rw [h1, Bool.and_false, Bool.false_or, decide_eq_true hge, Bool.true_and, h2, Bool.and_true]
      have ho := old.1 b hb (h + i) (by omega) j hj
      have harg1 : S * (2 * h) * b + w * (h + i) + j = k + (t - S * h) := by
        rw [hsub]; dsimp [L, k]; ring
      have harg2 : b * (2 * h) + (h + i) = bl * h + i := by rw [hbl2]; ring
      rwa [harg1, harg2] at ho
  · intro bl hbl r hr1 hr2
    let t := S * h * bl + r
    rw [hestep_bit t]
    by_cases hev : bl % 2 = 0
    · let b := bl / 2
      have hb : b < G := by omega
      have hbl2 : bl = 2 * b := by omega
      have ht_eq : t = L * b + r := by dsimp [t, L]; rw [hbl2]; ring
      have h1 : (repW L G low).testBit t = false := by
        rw [ht_eq, hrep_in b r hb (by omega), decide_eq_false (by omega)]
      have h2 : (decide (S * h ≤ t) && (x.testBit (k + (t - S * h)) && (repW L G low).testBit (t - S * h))) = false := by
        by_cases hge : S * h ≤ t
        · have hb1 : 1 ≤ b := by
            by_contra! hb0; have : b = 0 := by omega
            rw [this, mul_zero, zero_add] at ht_eq; omega
          have hsub : t - S * h = L * (b - 1) + (S * h + r) := by
            have hb_mul : L * b = L * (b - 1) + 2 * (S * h) := by
              have hbe : b = (b - 1) + 1 := by omega
              conv_lhs => rw [hbe]
              rw [mul_add, mul_one, hL2]
            rw [ht_eq, hb_mul]; omega
          have hrep0 : (repW L G low).testBit (t - S * h) = false := by
            rw [hsub, hrep_in (b - 1) (S * h + r) (by omega) (by omega), decide_eq_false (by omega)]
          rw [hrep0, Bool.and_false, Bool.and_false]
        · rw [decide_eq_false hge, Bool.false_and]
      rw [h1, h2, Bool.and_false, Bool.or_false]
    · let b := bl / 2
      have hb : b < G := by omega
      have hbl2 : bl = 2 * b + 1 := by omega
      have ht_eq : t = L * b + (S * h + r) := by dsimp [t, L]; rw [hbl2]; ring
      have h1 : (repW L G low).testBit t = false := by
        rw [ht_eq, hrep_in b (S * h + r) hb (by omega), decide_eq_false (by omega)]
      have hsub : t - S * h = L * b + r := by rw [ht_eq]; omega
      have h2 : (repW L G low).testBit (t - S * h) = false := by
        rw [hsub, hrep_in b r hb (by omega), decide_eq_false (by omega)]
      rw [h1, h2, Bool.and_false, Bool.and_false, Bool.and_false, Bool.or_false]
  · intro t ht
    rw [hestep_bit t]
    have hLG : L * G ≤ t := by dsimp [L]; nlinarith
    have h1 : (repW L G low).testBit t = false := hrep_out t hLG
    have h2 : (decide (S * h ≤ t) && (x.testBit (k + (t - S * h)) && (repW L G low).testBit (t - S * h))) = false := by
      by_cases hge : L * G ≤ t - S * h
      · rw [hrep_out _ hge, Bool.and_false, Bool.and_false]
      · by_cases hts : S * h ≤ t
        · have hb_lt : t - S * h < L * G := by omega
          have hGpos : 0 < G := by
            by_contra! h0; have : G = 0 := by omega
            rw [this, mul_zero] at hb_lt; omega
          have hsub : t - S * h = L * (G - 1) + (S * h + (t - L * G)) := by
            have hGt : L * G = L * (G - 1) + 2 * (S * h) := by
              have hGe : G = (G - 1) + 1 := by omega
              conv_lhs => rw [hGe]
              rw [mul_add, mul_one, hL2]
            omega
          have hrem : S * h + (t - L * G) < L := by omega
          have hrep0 : (repW L G low).testBit (t - S * h) = false := by
            rw [hsub, hrep_in (G - 1) (S * h + (t - L * G)) (by omega) hrem, decide_eq_false (by omega)]
          rw [hrep0, Bool.and_false, Bool.and_false]
        · rw [decide_eq_false hts, Bool.false_and]
    rw [h1, h2, Bool.and_false, Bool.or_false]


theorem expandRec_sound {S w : ℕ} (hw : 0 < w) (hS : w ≤ S) (d G x : ℕ) (f : ℕ → ℕ)
    (init : CleanLayout S w G (2 ^ d) x f) :
    CleanLayout S w (G * 2 ^ d) 1 (expandRec S w d G x) f := by
  induction d generalizing G x with
  | zero => simpa [expandRec] using init
  | succ d ih =>
    rw [expandRec]
    have init' : CleanLayout S w G (2 * 2 ^ d) x f := by
      rwa [show 2 * 2 ^ d = 2 ^ (d + 1) by ring]
    have hstep := estep_sound f hw hS (Nat.two_pow_pos d) init'
    have hres := ih (2 * G) (estep S w (2 ^ d) G x) hstep
    rwa [show 2 * G * 2 ^ d = G * 2 ^ (d + 1) by ring] at hres


theorem expandN_word {S w d : ℕ} (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ d, f i < 2 ^ w) :
    expandN S w d (word (2 ^ w) (2 ^ d) f) = word (2 ^ S) (2 ^ d) f := by
  have hfS : ∀ i < 2 ^ d, f i < 2 ^ S := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hinit : CleanLayout S w 1 (2 ^ d) (word (2 ^ w) (2 ^ d) f) f := by
    refine ⟨?_, ?_, ?_⟩
    · intro bl hbl i hi j hj
      have hb0 : bl = 0 := by omega
      subst hb0
      simpa [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] using word_testBit hf hi hj
    · intro bl hbl r hr1 _
      have hb0 : bl = 0 := by omega
      subst hb0
      simpa [Nat.mul_zero, Nat.zero_add] using high_word f hf hr1
    · intro t ht
      have hle : w * 2 ^ d ≤ t := le_trans (by simpa using Nat.mul_le_mul_right (2 ^ d) hS) ht
      exact high_word f hf hle
  have hfin := expandRec_sound hw hS d 1 _ f hinit
  simp only [one_mul] at hfin
  apply Nat.eq_of_testBit_eq; intro t
  unfold expandN
  by_cases ht : t < S * 2 ^ d
  · have hSpos : 0 < S := hw.trans_le hS
    let bl := t / S
    let r := t % S
    have hbl : bl < 2 ^ d := (Nat.div_lt_iff_lt_mul hSpos).2 (by simpa [mul_comm] using ht)
    have hr : r < S := Nat.mod_lt t hSpos
    have hteq : t = S * bl + r := (Nat.div_add_mod t S).symm
    rw [hteq, word_testBit hfS hbl hr]
    by_cases hrw : r < w
    · have h1 := hfin.1 bl hbl 0 one_pos r hrw
      simpa [Nat.mul_one, Nat.mul_zero, Nat.add_zero] using h1
    · have h1 := hfin.2.1 bl hbl r (by omega) (by omega)
      simp only [Nat.mul_one] at h1
      rw [h1, Nat.testBit_lt_two_pow ((hf bl hbl).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · have h1 := hfin.2.2 t (by simpa [Nat.mul_one] using Nat.not_lt.mp ht)
    rw [h1, high_word f hfS (Nat.not_lt.mp ht)]


noncomputable def W128 (f : ℕ → ℕ) : ℕ := word (2 ^ 128) NROW f

theorem W128_add (f g : ℕ → ℕ) : W128 f + W128 g = W128 (fun i => f i + g i) := word_add _ _ f g

theorem W128_sub (f g : ℕ → ℕ) (h : ∀ i < NROW, g i ≤ f i) : W128 f - W128 g = W128 (fun i => f i - g i) := word_sub _ _ f g h

theorem ones128_eq : ones128 = W128 (fun _ => 1) := by
  unfold ones128 cap128 rad128 W128
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ones NROW (2 ^ 128) (by decide)]

theorem ones32_eq : ones32 = word (2 ^ 32) (4 * NROW) (fun _ => 1) := by
  unfold ones32 cap128
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, show 128 * NROW = 32 * (4 * NROW) by ring,
    pow_mul, ones (4 * NROW) (2 ^ 32) (by decide)]

theorem grd128_eq : grd128 = W128 (fun _ => 2 ^ 127) := by
  unfold grd128 W128
  rw [ones128_eq, W128, Nat.one_shiftLeft, word_scale]
  exact word_congr fun _ _ => one_mul _


theorem mkG_eq (n : ℕ) : mkG n = word (2 ^ 128) n gLane := by
  induction n with
  | zero => simp [mkG, word]
  | succ n ih =>
    simp only [mkG, ih, word, Finset.sum_range_succ, Nat.shiftLeft_eq, pow_mul]

theorem microMask128_eq : microMask128 = word (2 ^ 128) 256 (fun _ => 2 ^ 28 - 1) := by
  unfold microMask128 rad128
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, show 256 * 128 = 128 * 256 by ring,
    pow_mul, ones 256 (2 ^ 128) (by decide), word_scale]
  exact word_congr fun _ _ => one_mul _

theorem gLane_lt {s : ℕ} (hs : s < 256) : gLane s < 2 ^ 40 := by
  unfold gLane; nlinarith


theorem micro128_eq {b : ℕ} (hb : MicroGrid.anchor b < 2 ^ 107) :
    micro128 (MicroGrid.anchor b) = word (2 ^ 128) 256 (fun s => MicroGrid.edge b (s + 1)) := by
  have ha : MicroGrid.anchor b >>> 49 < 2 ^ 58 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).2 (by
      calc MicroGrid.anchor b < 2 ^ 107 := hb
        _ = 2 ^ 58 * 2 ^ 49 := by norm_num)
  have hprod : ∀ s < 256, gLane s * (MicroGrid.anchor b >>> 49) < 2 ^ 128 := fun s hs => by
    have h1 := gLane_lt hs
    have h2 : gLane s * (MicroGrid.anchor b >>> 49) < 2 ^ 40 * 2 ^ 58 :=
      Nat.mul_lt_mul'' h1 ha
    exact h2.trans_le (by decide)
  have hedge_lt : ∀ s < 256, MicroGrid.edge b (s + 1) < 2 ^ 28 := fun s hs => by
    unfold MicroGrid.edge
    have h1 := gLane_lt hs
    have h2 : (MicroGrid.anchor b / 2 ^ 49) * gLane s < 2 ^ 58 * 2 ^ 40 := by
      rw [← Nat.shiftRight_eq_div_pow]
      exact Nat.mul_lt_mul'' ha h1
    change (MicroGrid.anchor b / 2 ^ 49) * gLane s / 2 ^ 70 < 2 ^ 28
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 70)).2 (h2.trans_le (by decide))
  unfold micro128 g128
  rw [mkG_eq 256, microMask128_eq, word_scale, word_shift_mask _ hprod (by decide : 28 + 70 ≤ 128)]
  refine word_congr fun s hs => ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mul_comm (gLane s)]
  change MicroGrid.edge b (s + 1) % 2 ^ 28 = MicroGrid.edge b (s + 1)
  exact Nat.mod_eq_of_lt (hedge_lt s hs)


theorem block128_eq (d b0 : ℕ) (hb : ∀ t < 2 ^ d, MicroGrid.anchor (b0 + t) < 2 ^ 107) :
    (block128 d (MicroGrid.anchor b0)).1 = MicroGrid.anchor (b0 + 2 ^ d) ∧
    (block128 d (MicroGrid.anchor b0)).2 =
      word (2 ^ 128) (256 * 2 ^ d) (fun i => MicroGrid.rawEdge (256 * b0 + i)) := by
  induction d generalizing b0 with
  | zero =>
    simp only [block128, pow_zero, mul_one]
    constructor
    · simp [MicroGrid.anchor]
    · rw [micro128_eq (by simpa using hb 0 (by decide))]
      refine word_congr fun s hs => ?_
      unfold MicroGrid.rawEdge
      have hdiv : (256 * b0 + s) / 256 = b0 := by omega
      have hmod : (256 * b0 + s) % 256 = s := by omega
      change MicroGrid.edge b0 (s + 1) = MicroGrid.edge ((256 * b0 + s) / 256) ((256 * b0 + s) % 256 + 1)
      rw [hdiv, hmod]
  | succ d ih =>
    have hL := ih b0 (fun t ht => hb t (by rw [pow_succ]; omega))
    have hR := ih (b0 + 2 ^ d) (fun t ht => by
      rw [Nat.add_assoc]; exact hb (2 ^ d + t) (by rw [pow_succ]; omega))
    simp only [block128]
    rw [hL.1, hL.2, hR.1, hR.2]
    constructor
    · rw [Nat.add_assoc, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]
    · unfold word
      rw [Nat.shiftLeft_eq, show 256 * 2 ^ (d + 1) = 256 * 2 ^ d + 256 * 2 ^ d by ring,
        Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [show 256 * (b0 + 2 ^ d) + j = 256 * b0 + (256 * 2 ^ d + j) by ring,
        pow_add, mul_assoc]
      congr 1
      rw [← pow_mul (2 : ℕ) 128 (256 * 2 ^ d), show 128 * (256 * 2 ^ d) = 128 * 256 * 2 ^ d by ring]
      ring


theorem clampRow_eq (e : ℕ → ℕ) (he : Valid128 e) (keep : ℕ) (hk : keep ≤ NROW) :
    clampRow (W128 e) keep = W128 (fun i => if i < keep then e i else BCUT) := by
  unfold clampRow W128
  by_cases hkn : keep = NROW
  · subst hkn; simp only [↓reduceIte]; exact word_congr fun i hi => by simp [hi]
  · simp only [hkn, ↓reduceIte]
    have hstop : (1 : ℕ) <<< (128 * keep) = (2 ^ 128) ^ keep := by
      rw [Nat.one_shiftLeft, pow_mul]
    have hsp := word_split_pw (2 ^ 128) NROW keep hk e
    have hlow : word (2 ^ 128) keep e < (2 ^ 128) ^ keep :=
      word_bound (2 ^ 128) keep e (Nat.two_pow_pos 128) (fun i hi => he i (by omega))
    have hmod : word (2 ^ 128) NROW e % ((1 : ℕ) <<< (128 * keep)) = word (2 ^ 128) keep e := by
      rw [hstop, hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
    have hones_keep : ((1 : ℕ) <<< (128 * keep) - 1) / (rad128 - 1) = word (2 ^ 128) keep (fun _ => 1) := by
      rw [hstop, rad128, Nat.one_shiftLeft, ones keep (2 ^ 128) (by decide)]
    have hones_tail : ones128 - ((1 : ℕ) <<< (128 * keep) - 1) / (rad128 - 1) =
        (2 ^ 128) ^ keep * word (2 ^ 128) (NROW - keep) (fun _ => 1) := by
      rw [ones128_eq, W128, hones_keep, word_split_pw (2 ^ 128) NROW keep hk (fun _ => 1), Nat.add_sub_cancel_left]
    rw [hmod, hones_tail, word_split_pw (2 ^ 128) NROW keep hk (fun i => if i < keep then e i else BCUT)]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact word_congr fun i hi => by simp [hi]
    · rw [← mul_assoc, mul_comm BCUT, mul_assoc, word_mul_left]
      refine congrArg ((2 ^ 128) ^ keep * ·) ?_
      exact word_congr fun j _ => by
        have hge : ¬(keep + j < keep) := by omega
        simp [hge]


theorem reciprocal_div {v p m : ℕ} (hp : 0 < p) (hlo : 2 ^ 32 ≤ p * m)
    (hhi : p * m < 2 ^ 32 + p) (hcap : (v + p - 1) * (p - 1) < 2 ^ 32) :
    (v * m) / 2 ^ 32 = v / p := by
  let q := v / p
  let r := v % p
  have hv : v = q * p + r := by have := Nat.div_add_mod' v p; dsimp [q, r]; omega
  have hr : r < p := Nat.mod_lt v hp
  have h1 : q * 2 ^ 32 ≤ v * m := by
    calc q * 2 ^ 32 ≤ q * (p * m) := Nat.mul_le_mul_left q hlo
      _ = q * p * m := by ring
      _ ≤ (q * p + r) * m := Nat.mul_le_mul_right m (Nat.le_add_right _ _)
      _ = v * m := by rw [← hv]
  have h2 : v * m < (q + 1) * 2 ^ 32 := by
    have hqp : q * p ≤ v := by omega
    have hp1 : p * m ≤ 2 ^ 32 + (p - 1) := by omega
    have hpm : p * (v * m) < p * ((q + 1) * 2 ^ 32) := by
      have hLHS : p * (v * m) = q * p * (p * m) + r * (p * m) := by rw [hv]; ring
      rw [hLHS]
      have ha : q * p * (p * m) ≤ q * p * 2 ^ 32 + v * (p - 1) := by
        calc q * p * (p * m) ≤ q * p * (2 ^ 32 + (p - 1)) := Nat.mul_le_mul_left _ hp1
          _ = q * p * 2 ^ 32 + q * p * (p - 1) := by ring
          _ ≤ q * p * 2 ^ 32 + v * (p - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hqp) _
      have hb : r * (p * m) ≤ (p - 1) * 2 ^ 32 + (p - 1) * (p - 1) := by
        calc r * (p * m) ≤ (p - 1) * (2 ^ 32 + (p - 1)) := Nat.mul_le_mul (by omega) hp1
          _ = (p - 1) * 2 ^ 32 + (p - 1) * (p - 1) := by ring
      have hc : (v + p - 1) * (p - 1) = v * (p - 1) + (p - 1) * (p - 1) := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.add_mul]
      have hd : p * ((q + 1) * 2 ^ 32) = q * p * 2 ^ 32 + (p - 1) * 2 ^ 32 + 2 ^ 32 := by
        cases p with
        | zero => omega
        | succ p' => simp; ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hpm
  have hle : q ≤ (v * m) / 2 ^ 32 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 32)).mpr h1
  have hlt : (v * m) / 2 ^ 32 < q + 1 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mpr h2
  omega


theorem remP128_eq {f : ℕ → ℕ} {p m : ℕ} (hp : 0 < p) (hp51 : p ≤ 52)
    (hlo : 2 ^ 32 ≤ p * m) (hhi : p * m < 2 ^ 32 + p) (hm : m ≤ 2 ^ 32)
    (hf : ∀ i < NROW, f i ≤ BCUT) :
    remP128 (W128 f) p m = W128 (fun i => f i % p) := by
  have hval : Valid128 (fun i => f i * m) := fun i hi => by
    have h1 := Nat.mul_le_mul (hf i hi) hm
    unfold BCUT at h1
    exact h1.trans_lt (by decide)
  have hq : ∀ i < NROW, ((f i * m) >>> 32) % 2 ^ 26 = f i / p := fun i hi => by
    rw [Nat.shiftRight_eq_div_pow]
    have hcap : (f i + p - 1) * (p - 1) < 2 ^ 32 := by
      have h1 := hf i hi; unfold BCUT at h1
      calc (f i + p - 1) * (p - 1) ≤ (64000000 + 51) * 51 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 32 := by decide
    rw [reciprocal_div hp hlo hhi hcap, Nat.mod_eq_of_lt]
    have h1 := hf i hi; unfold BCUT at h1
    exact (Nat.div_le_self _ _).trans_lt (by omega)
  have hmask : ones128 * (2 ^ 26 - 1) = W128 (fun _ => 2 ^ 26 - 1) := by
    rw [ones128_eq, W128, word_scale]; exact word_congr fun _ _ => one_mul _
  have hdiv : ((W128 f * m) >>> 32) &&& (ones128 * (2 ^ 26 - 1)) = W128 (fun i => f i / p) := by
    unfold W128 at hmask ⊢
    rw [word_scale, hmask, word_shift_mask _ hval (by decide : 26 + 32 ≤ 128)]
    exact word_congr hq
  unfold remP128
  rw [hdiv, W128, W128, word_mul_left, word_sub _ _ _ _ (fun i _ => Nat.mul_div_le (f i) p)]
  exact word_congr fun i _ => by have := Nat.div_add_mod (f i) p; omega


theorem scalar_mux128 {x y : ℕ} (t : Bool) (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) :
    x ^^^ ((x ^^^ y) &&& (t.toNat * (2 ^ 128 - 1))) = if t then y else x := by
  cases t
  · simp
  · simp only [Bool.toNat_true, one_mul, ↓reduceIte]
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow hx hy)]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_xor]; cases x.testBit j <;> cases y.testBit j <;> decide


theorem condMove128_eq {x r : ℕ → ℕ} {b : ℕ} (hb : b < 128)
    (hx : Valid128 x) (hr : Valid128 r)
    (hsh : ∀ i < NROW, x i <<< (1 <<< b) < 2 ^ 128) :
    condMove128 (W128 x) (W128 r) b =
      W128 (fun i => if (r i).testBit b then x i <<< (1 <<< b) else x i) := by
  have hsel_bit : (W128 r >>> b) &&& ones128 = W128 (fun i => ((r i).testBit b).toNat) := by
    have h1 := word_shift_mask (w := 128) (n := NROW) (s := b) (k := 1) r hr (by omega)
    have hones : word (2 ^ 128) NROW (fun _ => 2 ^ 1 - 1) = ones128 := by rw [ones128_eq, W128]; rfl
    rw [hones] at h1
    unfold W128
    rw [h1]
    exact word_congr fun i _ => by
      simp only [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow, pow_one]
  have hsel : ((W128 r >>> b) &&& ones128) * (2 ^ 128 - 1) =
      W128 (fun i => ((r i).testBit b).toNat * (2 ^ 128 - 1)) := by
    rw [hsel_bit, W128, W128, word_scale]
  have hvsel : Valid128 (fun i => ((r i).testBit b).toNat * (2 ^ 128 - 1)) := fun i _ => by
    dsimp only; cases (r i).testBit b <;> decide
  have hvxor : Valid128 (fun i => x i ^^^ (x i <<< (1 <<< b))) := fun i hi =>
    Nat.xor_lt_two_pow (hx i hi) (hsh i hi)
  unfold condMove128
  dsimp only
  rw [hsel]
  unfold W128
  rw [word_left, word_xor _ _ hx hsh, word_and _ _ hvxor hvsel,
    word_xor _ _ hx (fun i hi => Nat.and_lt_two_pow _ (hvsel i hi))]
  exact word_congr fun i hi => scalar_mux128 _ (hx i hi) (hsh i hi)


theorem move128_eq (d : ℕ) (hd : d ≤ 6) (x r : ℕ → ℕ) (hr : Valid128 r)
    (hx : ∀ i < NROW, x i <<< (2 ^ d - 1) < 2 ^ 128) :
    move128 d (W128 x) (W128 r) = W128 (fun i => x i <<< (r i % 2 ^ d)) := by
  induction d with
  | zero =>
    simp only [move128, pow_zero, Nat.mod_one, Nat.shiftLeft_zero]
  | succ d ih =>
    have hle : 2 ^ d - 1 ≤ 2 ^ (d + 1) - 1 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ d + 1); omega
    have hx' : ∀ i < NROW, x i <<< (2 ^ d - 1) < 2 ^ 128 := fun i hi => by
      rw [Nat.shiftLeft_eq]
      calc x i * 2 ^ (2 ^ d - 1) ≤ x i * 2 ^ (2 ^ (d + 1) - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
        _ < 2 ^ 128 := by simpa [Nat.shiftLeft_eq] using hx i hi
    have hprev := ih (by omega) hx'
    have hvy : Valid128 (fun i => x i <<< (r i % 2 ^ d)) := fun i hi => by
      dsimp only
      have hm : r i % 2 ^ d ≤ 2 ^ d - 1 := by
        have := Nat.mod_lt (r i) (Nat.two_pow_pos d); omega
      rw [Nat.shiftLeft_eq]
      calc x i * 2 ^ (r i % 2 ^ d) ≤ x i * 2 ^ (2 ^ d - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
        _ < 2 ^ 128 := by simpa [Nat.shiftLeft_eq] using hx' i hi
    have hsh : ∀ i < NROW, (x i <<< (r i % 2 ^ d)) <<< (1 <<< d) < 2 ^ 128 := fun i hi => by
      have hm : r i % 2 ^ d + 2 ^ d ≤ 2 ^ (d + 1) - 1 := by
        have := Nat.mod_lt (r i) (Nat.two_pow_pos d); rw [pow_succ]; omega
      rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_assoc, ← pow_add]
      calc x i * 2 ^ (r i % 2 ^ d + 2 ^ d) ≤ x i * 2 ^ (2 ^ (d + 1) - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
        _ < 2 ^ 128 := by simpa [Nat.shiftLeft_eq] using hx i hi
    rw [move128, hprev, condMove128_eq (by omega) hvy hr hsh]
    unfold W128
    refine word_congr fun i _ => ?_
    have hmod_step : r i % 2 ^ (d + 1) = r i % 2 ^ d + ((r i).testBit d).toNat * 2 ^ d := by
      rw [Nat.toNat_testBit, pow_succ, Nat.mod_mul]; ring
    rw [hmod_step]
    cases hbit : (r i).testBit d
    · simp
    · simp only [Bool.toNat_true, one_mul, ↓reduceIte, Nat.shiftLeft_eq, pow_add, mul_assoc]


theorem badP128_eq {e : ℕ → ℕ} (he : ∀ i < NROW, e i ≤ BCUT) {p m pat bits : ℕ}
    (hp : 0 < p) (hp51 : p ≤ 52) (hlo : 2 ^ 32 ≤ p * m) (hhi : p * m < 2 ^ 32 + p)
    (hm : m ≤ 2 ^ 32) (hb : bits ≤ 6) (hpb : p ≤ 2 ^ bits) (hpat : pat <<< (2 ^ bits - 1) < 2 ^ 128) :
    badP128 (W128 e) p m pat bits = W128 (fun i => pat <<< (e i % p)) := by
  have hr : Valid128 (fun i => e i % p) := fun i _ =>
    (Nat.mod_lt _ hp).trans_le (hp51.trans (by decide))
  have hscale : ones128 * pat = W128 (fun _ => pat) := by
    rw [ones128_eq, W128, W128, word_scale]; exact word_congr fun _ _ => one_mul _
  unfold badP128
  rw [remP128_eq hp hp51 hlo hhi hm he, hscale, move128_eq bits hb _ _ hr (fun _ _ => hpat)]
  unfold W128
  exact word_congr fun i _ => by
    rw [Nat.mod_eq_of_lt ((Nat.mod_lt (e i) hp).trans_le hpb)]


theorem widthMask128_eq {d : ℕ → ℕ} (hd : ∀ i < NROW, d i ≤ 32) :
    widthMask128 (W128 d) = W128 (fun i => 2 ^ (d i) - 1) := by
  have hr : Valid128 d := fun i hi => (hd i hi).trans_lt (by decide)
  unfold widthMask128
  rw [ones128_eq, move128_eq 6 le_rfl _ _ hr (fun _ _ => by decide)]
  unfold W128
  rw [word_sub _ _ _ _ (fun i hi => by
      have hlt : d i < 2 ^ 6 := (hd i hi).trans_lt (by decide)
      rw [Nat.mod_eq_of_lt hlt, Nat.one_shiftLeft]
      exact Nat.one_le_two_pow)]
  exact word_congr fun i hi => by
    rw [Nat.mod_eq_of_lt ((hd i hi).trans_lt (by decide)), Nat.one_shiftLeft]


noncomputable def kPatW9 : PLift (
    (∀ (r : Fin 2) (j : Fin 32), ((1431655765 <<< r.val).testBit j.val) = decide (j.val % 2 = r.val)) ∧
    (∀ (r : Fin 3) (j : Fin 32), ((1227133513 <<< r.val).testBit j.val) = decide (j.val % 3 = r.val)) ∧
    (∀ (r : Fin 5) (j : Fin 32), ((1108378657 <<< r.val).testBit j.val) = decide (j.val % 5 = r.val)) ∧
    (∀ (r : Fin 7) (j : Fin 32), ((270549121 <<< r.val).testBit j.val) = decide (j.val % 7 = r.val)) ∧
    (∀ (r : Fin 11) (j : Fin 32), ((4196353 <<< r.val).testBit j.val) = decide (j.val % 11 = r.val)) ∧
    (∀ (r : Fin 13) (j : Fin 32), ((67117057 <<< r.val).testBit j.val) = decide (j.val % 13 = r.val)) ∧
    (∀ (r : Fin 17) (j : Fin 32), ((131073 <<< r.val).testBit j.val) = decide (j.val % 17 = r.val)) ∧
    (∀ (r : Fin 19) (j : Fin 32), ((524289 <<< r.val).testBit j.val) = decide (j.val % 19 = r.val)) ∧
    (∀ (r : Fin 23) (j : Fin 32), ((8388609 <<< r.val).testBit j.val) = decide (j.val % 23 = r.val))) :=
  ⟨by decide +kernel⟩


theorem pat_dvd_bit {p pat e j : ℕ} (hp : 0 < p) (hj : j < 32) (hje : j ≤ e)
    (hspec : ∀ (r : Fin p) (k : Fin 32), ((pat <<< r.val).testBit k.val) = decide (k.val % p = r.val)) :
    (pat <<< (e % p)).testBit j = decide (p ∣ e - j) := by
  have h := hspec ⟨e % p, Nat.mod_lt e hp⟩ ⟨j, hj⟩
  dsimp only at h
  rw [h]; congr 1; apply propext
  rw [Nat.dvd_iff_mod_eq_zero]
  have heq : e = (e - j) + j := (Nat.sub_add_cancel hje).symm
  have hmod_e : e % p = ((e - j) % p + j % p) % p := by
    conv_lhs => rw [heq, Nat.add_mod]
  have hr1 : (e - j) % p < p := Nat.mod_lt _ hp
  have hr2 : j % p < p := Nat.mod_lt _ hp
  constructor
  · intro h1
    rw [h1] at hmod_e
    have hr3 : e % p < p := Nat.mod_lt e hp
    by_cases hz : (e - j) % p = 0
    · exact hz
    · have hsum : (e - j) % p + e % p < 2 * p := by omega
      by_cases hlt : (e - j) % p + e % p < p
      · rw [Nat.mod_eq_of_lt hlt] at hmod_e; omega
      · have hsub : ((e - j) % p + e % p) % p = (e - j) % p + e % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod_e; omega
  · intro h0
    rw [h0, Nat.zero_add, Nat.mod_mod] at hmod_e
    exact hmod_e.symm


theorem badScalarW9_lt (e : ℕ) : badScalarW9 e < 2 ^ 128 := by
  have hsh : ∀ p pat : ℕ, 0 < p → pat < 2 ^ 32 → p ≤ 23 → pat <<< (e % p) < 2 ^ 128 := by
    intro p pat hp hpat hp23
    rw [Nat.shiftLeft_eq]
    have h1 : 2 ^ (e % p) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) ((Nat.mod_lt e hp).le.trans hp23)
    exact (Nat.mul_le_mul hpat.le h1).trans_lt (by decide)
  unfold badScalarW9
  repeat' apply Nat.or_lt_two_pow
  all_goals exact hsh _ _ (by decide) (by decide) (by decide)

theorem liveScalarW9_lt {d e : ℕ} (hd : d ≤ 32) : liveScalarW9 d e < 2 ^ 32 := by
  have h1 : 2 ^ d - 1 < 2 ^ 32 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have := Nat.two_pow_pos d; omega
  exact Nat.xor_lt_two_pow h1 (Nat.and_le_left.trans_lt h1)


theorem liveScalarW9_bit {d e j : ℕ} (hj : j < 32) (hde : d ≤ e) :
    (liveScalarW9 d e).testBit j = true ↔ j < d ∧ (e - j).Coprime W9 := by
  have hcop : (e - j).Coprime W9 ↔
      ¬(2 ∣ e - j) ∧ ¬(3 ∣ e - j) ∧ ¬(5 ∣ e - j) ∧ ¬(7 ∣ e - j) ∧
      ¬(11 ∣ e - j) ∧ ¬(13 ∣ e - j) ∧ ¬(17 ∣ e - j) ∧ ¬(19 ∣ e - j) ∧ ¬(23 ∣ e - j) := by
    have atp (p : ℕ) (hp : p.Prime) : (e - j).Coprime p ↔ ¬(p ∣ e - j) :=
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    rw [show W9 = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23))))))) by decide]
    simp only [Nat.coprime_mul_iff_right, atp 2 (by decide), atp 3 (by decide),
      atp 5 (by decide), atp 7 (by decide), atp 11 (by decide), atp 13 (by decide),
      atp 17 (by decide), atp 19 (by decide), atp 23 (by decide)]
  simp only [liveScalarW9, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hjd : j < d
  · have hje : j ≤ e := hjd.le.trans hde
    obtain ⟨p2, p3, p5, p7, p11, p13, p17, p19, p23⟩ := kPatW9.down
    have hbad : (badScalarW9 e).testBit j = true ↔ ¬(e - j).Coprime W9 := by
      simp only [badScalarW9, Nat.testBit_or, Bool.or_eq_true,
        pat_dvd_bit (by decide) hj hje p2, pat_dvd_bit (by decide) hj hje p3,
        pat_dvd_bit (by decide) hj hje p5, pat_dvd_bit (by decide) hj hje p7,
        pat_dvd_bit (by decide) hj hje p11, pat_dvd_bit (by decide) hj hje p13,
        pat_dvd_bit (by decide) hj hje p17, pat_dvd_bit (by decide) hj hje p19,
        pat_dvd_bit (by decide) hj hje p23, decide_eq_true_eq, hcop]
      tauto
    cases hx : (badScalarW9 e).testBit j <;> simp_all
  · simp [hjd]


theorem liveW9_eq {e d : ℕ → ℕ} (he : ∀ i < NROW, e i ≤ BCUT) (hd : ∀ i < NROW, d i ≤ 32) :
    liveW9 (W128 e) (W128 d) = W128 (fun i => liveScalarW9 (d i) (e i)) := by
  have hb : badW9All (W128 e) = W128 (fun i => badScalarW9 (e i)) := by
    unfold badW9All
    rw [badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        badP128_eq he (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hsh : ∀ p pat : ℕ, 0 < p → pat < 2 ^ 32 → p ≤ 23 → ∀ i < NROW, pat <<< (e i % p) < 2 ^ 128 := by
      intro p pat hp hpat hp23 i _
      rw [Nat.shiftLeft_eq]
      have h1 : 2 ^ (e i % p) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) ((Nat.mod_lt _ hp).le.trans hp23)
      exact (Nat.mul_le_mul hpat.le h1).trans_lt (by decide)
    unfold W128
    repeat' rw [word_or]
    · rfl
    all_goals
      intro i hi
      repeat' apply Nat.or_lt_two_pow
      all_goals exact hsh _ _ (by decide) (by decide) (by decide) i hi
  have hvw : Valid128 (fun i => 2 ^ (d i) - 1) := fun i hi => by
    dsimp only
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (hd i hi)
    have := Nat.two_pow_pos (d i); omega
  unfold liveW9
  dsimp only
  rw [widthMask128_eq hd, hb]
  unfold W128
  rw [word_and _ _ hvw (fun i _ => badScalarW9_lt (e i)),
    word_xor _ _ hvw (fun i hi => Nat.and_le_left.trans_lt (hvw i hi))]
  rfl


noncomputable def kBytePop : PLift (∀ x : Fin 256,
    pQuart x.val ≤ 68 ∧ pWhole x.val = pCount x.val 0 8 ∧ pWhole x.val ≤ 8) :=
  ⟨by decide +kernel⟩

theorem p_and_cons {a b p q : ℕ} (ha : a < 256) (hp : p < 256) :
    (a + 256 * b) &&& (p + 256 * q) = (a &&& p) + 256 * (b &&& q) := by
  have hm := Nat.and_mod_two_pow (a := a + 256 * b) (b := p + 256 * q) (n := 8)
  have hd := Nat.and_div_two_pow (a := a + 256 * b) (b := p + 256 * q) (n := 8)
  change ((a + 256 * b) &&& (p + 256 * q)) % 256 = ((a + 256 * b) % 256) &&& ((p + 256 * q) % 256) at hm
  change ((a + 256 * b) &&& (p + 256 * q)) / 256 = ((a + 256 * b) / 256) &&& ((p + 256 * q) / 256) at hd
  rw [show (a + 256 * b) % 256 = a by omega, show (p + 256 * q) % 256 = p by omega] at hm
  rw [show (a + 256 * b) / 256 = b by omega, show (p + 256 * q) / 256 = q by omega] at hd
  omega


theorem p_and4 {a b c d m : ℕ} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hm : m < 256) :
    pFour a b c d &&& pFour m m m m = pFour (a &&& m) (b &&& m) (c &&& m) (d &&& m) := by
  simp only [pFour, p_and_cons ha hm, p_and_cons hb hm, p_and_cons hc hm]

theorem p_ignore_high {a b k m : ℕ} (hm : m < 2 ^ k) : (a + 2 ^ k * b) &&& m = a &&& m := by
  have strip (x : ℕ) : x &&& m = (x % 2 ^ k) &&& m := by
    have h := Nat.and_mod_two_pow (a := x) (b := m) (n := k)
    rwa [Nat.mod_eq_of_lt (Nat.and_lt_two_pow x hm), Nat.mod_eq_of_lt hm] at h
  rw [strip (a + 2 ^ k * b), strip a, Nat.add_mul_mod_self_left]

theorem pCount_add (x s n k : ℕ) : pCount x s (n + k) = pCount x s n + pCount x (s + n) k := by
  induction k with
  | zero => simp [pCount]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, pCount, pCount, ih]
    simp only [Nat.add_assoc]


theorem pCount_block (x s n : ℕ) (hn : n ≤ 8) :
    pCount x s n = pCount ((x / 2 ^ s) % 256) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 8 := by omega
    have hb : ((x / 2 ^ s) % (2 ^ 8)).testBit n = x.testBit (s + n) := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm n s]; simp [hn']
    change ((x / 2 ^ s) % 256).testBit n = x.testBit (s + n) at hb
    simp only [pCount, Nat.zero_add, ih (by omega), hb]

theorem pCount_card (x n : ℕ) : pCount x 0 n = ((range n).filter (fun j => x.testBit j)).card := by
  induction n with
  | zero => simp [pCount]
  | succ n ih =>
    by_cases h : x.testBit n <;> simp [pCount, ih, range_add_one, filter_insert, h]


theorem pop32Scalar_eq_card {x : ℕ} (hx : x < 2 ^ 32) :
    pop32Scalar x = ((range 32).filter (fun j => x.testBit j)).card := by
  let d0 : Fin 256 := ⟨x % 256, Nat.mod_lt _ (by decide)⟩
  let d1 : Fin 256 := ⟨(x / 256) % 256, Nat.mod_lt _ (by decide)⟩
  let d2 : Fin 256 := ⟨(x / 65536) % 256, Nat.mod_lt _ (by decide)⟩
  let d3 : Fin 256 := ⟨(x / 16777216) % 256, Nat.mod_lt _ (by decide)⟩
  have hdec : pFour d0 d1 d2 d3 = x := by dsimp [pFour, d0, d1, d2, d3]; omega
  have h1 : pFour d0 d1 d2 d3 - ((pFour d0 d1 d2 d3 >>> 1) &&& 0x55555555) =
      pFour (pHalf d0) (pHalf d1) (pHalf d2) (pHalf d3) := by
    have hsh : pFour d0 d1 d2 d3 >>> 1 =
        pFour (d0.val / 2 + 128 * (d1.val % 2)) (d1.val / 2 + 128 * (d2.val % 2))
          (d2.val / 2 + 128 * (d3.val % 2)) (d3.val / 2) := by
      simp only [pFour, Nat.shiftRight_eq_div_pow]; omega
    rw [hsh, show (0x55555555 : ℕ) = pFour 85 85 85 85 by decide,
      p_and4 (by omega) (by omega) (by omega) (by decide)]
    simp only [show (128 : ℕ) = 2 ^ 7 by decide, p_ignore_high (by decide : 85 < 2 ^ 7)]
    have hle : ∀ u : ℕ, u / 2 &&& 85 ≤ u := fun u => Nat.and_le_left.trans (by omega)
    have := hle d0.val; have := hle d1.val; have := hle d2.val; have := hle d3.val
    simp only [pFour, pHalf]; omega
  have h2 : let h := pFour (pHalf d0) (pHalf d1) (pHalf d2) (pHalf d3)
      (h &&& 0x33333333) + ((h >>> 2) &&& 0x33333333) =
      pFour (pQuart d0) (pQuart d1) (pQuart d2) (pQuart d3) := by
    dsimp only
    have hlt : ∀ u : Fin 256, pHalf u.val < 256 := fun u => (Nat.sub_le _ _).trans_lt u.isLt
    have hsh : pFour (pHalf d0) (pHalf d1) (pHalf d2) (pHalf d3) >>> 2 =
        pFour (pHalf d0 / 4 + 64 * (pHalf d1 % 4)) (pHalf d1 / 4 + 64 * (pHalf d2 % 4))
          (pHalf d2 / 4 + 64 * (pHalf d3 % 4)) (pHalf d3 / 4) := by
      simp only [pFour, Nat.shiftRight_eq_div_pow]; omega
    have h0 := hlt d0; have h1' := hlt d1; have h2' := hlt d2
    rw [hsh, show (0x33333333 : ℕ) = pFour 51 51 51 51 by decide,
      p_and4 h0 h1' h2' (by decide), p_and4 (by omega) (by omega) (by omega) (by decide)]
    simp only [show (64 : ℕ) = 2 ^ 6 by decide, p_ignore_high (by decide : 51 < 2 ^ 6)]
    simp only [pFour, pQuart]; omega
  have h3 : let t := pFour (pQuart d0) (pQuart d1) (pQuart d2) (pQuart d3)
      (t &&& 0x0f0f0f0f) + ((t >>> 4) &&& 0x0f0f0f0f) =
      pFour (pWhole d0) (pWhole d1) (pWhole d2) (pWhole d3) := by
    dsimp only
    have b0 := (kBytePop.down d0).1; have b1 := (kBytePop.down d1).1
    have b2 := (kBytePop.down d2).1; have b3 := (kBytePop.down d3).1
    have hsh : pFour (pQuart d0) (pQuart d1) (pQuart d2) (pQuart d3) >>> 4 =
        pFour (pQuart d0 / 16 + 16 * (pQuart d1 % 16)) (pQuart d1 / 16 + 16 * (pQuart d2 % 16))
          (pQuart d2 / 16 + 16 * (pQuart d3 % 16)) (pQuart d3 / 16) := by
      simp only [pFour, Nat.shiftRight_eq_div_pow]; omega
    rw [hsh, show (0x0f0f0f0f : ℕ) = pFour 15 15 15 15 by decide,
      p_and4 (by omega) (by omega) (by omega) (by decide),
      p_and4 (by omega) (by omega) (by omega) (by decide)]
    simp only [show (16 : ℕ) = 2 ^ 4 by decide, p_ignore_high (by decide : 15 < 2 ^ 4)]
    simp only [pFour, pWhole, show (2 ^ 4 : ℕ) = 16 by decide]; omega
  have h4 : let b := pFour (pWhole d0) (pWhole d1) (pWhole d2) (pWhole d3)
      let b1 := (b &&& 0x00ff00ff) + ((b >>> 8) &&& 0x00ff00ff)
      (b1 &&& 0x0000ffff) + ((b1 >>> 16) &&& 0x0000ffff) =
      pWhole d0 + pWhole d1 + pWhole d2 + pWhole d3 := by
    dsimp only
    have w0 := (kBytePop.down d0).2.2; have w1 := (kBytePop.down d1).2.2
    have w2 := (kBytePop.down d2).2.2; have w3 := (kBytePop.down d3).2.2
    have hm1 : pFour (pWhole d0) (pWhole d1) (pWhole d2) (pWhole d3) &&& 0x00ff00ff =
        pFour (pWhole d0) 0 (pWhole d2) 0 := by
      rw [show (0x00ff00ff : ℕ) = pFour 255 0 255 0 by decide]
      simp only [pFour]
      rw [p_and_cons (by omega) (by decide), p_and_cons (by omega) (by decide),
        p_and_cons (by omega) (by decide)]
      simp only [Nat.and_zero]
      rw [show (255 : ℕ) = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : pWhole d0 < 2 ^ 8),
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : pWhole d2 < 2 ^ 8)]
    have hsh8 : pFour (pWhole d0) (pWhole d1) (pWhole d2) (pWhole d3) >>> 8 =
        pFour (pWhole d1) (pWhole d2) (pWhole d3) 0 := by
      simp only [pFour, Nat.shiftRight_eq_div_pow]; omega
    have hm2 : pFour (pWhole d1) (pWhole d2) (pWhole d3) 0 &&& 0x00ff00ff =
        pFour (pWhole d1) 0 (pWhole d3) 0 := by
      rw [show (0x00ff00ff : ℕ) = pFour 255 0 255 0 by decide]
      simp only [pFour]
      rw [p_and_cons (by omega) (by decide), p_and_cons (by omega) (by decide),
        p_and_cons (by omega) (by decide)]
      simp only [Nat.and_zero]
      rw [show (255 : ℕ) = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : pWhole d1 < 2 ^ 8),
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : pWhole d3 < 2 ^ 8)]
    rw [hm1, hsh8, hm2]
    have hadd8 : pFour (pWhole d0) 0 (pWhole d2) 0 + pFour (pWhole d1) 0 (pWhole d3) 0 =
        (pWhole d0 + pWhole d1) + 65536 * (pWhole d2 + pWhole d3) := by
      simp only [pFour]; omega
    rw [hadd8]
    have hlo16 : ((pWhole d0 + pWhole d1) + 65536 * (pWhole d2 + pWhole d3)) &&& 0x0000ffff =
        pWhole d0 + pWhole d1 := by
      rw [show (0x0000ffff : ℕ) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        show (65536 : ℕ) = 2 ^ 16 by decide, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hhi16 : (((pWhole d0 + pWhole d1) + 65536 * (pWhole d2 + pWhole d3)) >>> 16) &&& 0x0000ffff =
        pWhole d2 + pWhole d3 := by
      rw [Nat.shiftRight_eq_div_pow, show (65536 : ℕ) = 2 ^ 16 by decide,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos 16), Nat.div_eq_of_lt (by omega : pWhole d0 + pWhole d1 < 2 ^ 16),
        Nat.zero_add, show (0x0000ffff : ℕ) = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    rw [hlo16, hhi16]; omega
  have htot : pop32Scalar x = pWhole d0 + pWhole d1 + pWhole d2 + pWhole d3 := by
    conv_lhs => rw [← hdec]
    unfold pop32Scalar; dsimp only; rw [h1, h2, h3, h4]
  rw [htot, ← pCount_card]
  simp only [(kBytePop.down _).2.1]
  have b0 : pCount d0.val 0 8 = pCount x 0 8 := by dsimp [d0]; simpa using (pCount_block x 0 8 (by decide)).symm
  have b1 : pCount d1.val 0 8 = pCount x 8 8 := by dsimp [d1]; simpa using (pCount_block x 8 8 (by decide)).symm
  have b2 : pCount d2.val 0 8 = pCount x 16 8 := by dsimp [d2]; simpa using (pCount_block x 16 8 (by decide)).symm
  have b3 : pCount d3.val 0 8 = pCount x 24 8 := by dsimp [d3]; simpa using (pCount_block x 24 8 (by decide)).symm
  rw [b0, b1, b2, b3, show (32 : ℕ) = 24 + 8 by decide, pCount_add,
    show (24 : ℕ) = 16 + 8 by decide, pCount_add x 0 16,
    show (16 : ℕ) = 8 + 8 by decide, pCount_add x 0 8]


theorem word_pop32_4x {f : ℕ → ℕ} (hf : ∀ i < 4 * NROW, f i < 2 ^ 32) :
    pop32_4x (word (2 ^ 32) (4 * NROW) f) = word (2 ^ 32) (4 * NROW) (fun i => pop32Scalar (f i)) := by
  let N := 4 * NROW
  have shift_and32 : ∀ (g : ℕ → ℕ) (s m : ℕ), (∀ i < N, g i < 2 ^ 32) → m < 2 ^ 32 →
      s ≤ 32 → (m &&& (2 ^ (32 - s) - 1)) = m →
      (word (2 ^ 32) N g >>> s) &&& (ones32 * m) = word (2 ^ 32) N (fun i => (g i >>> s) &&& m) := by
    intro g s m hg hm hs hfit
    have hms : ones32 * m = word (2 ^ 32) N (fun _ => m) := by
      rw [ones32_eq, word_scale]; exact word_congr fun _ _ => one_mul m
    rw [hms]
    apply Nat.eq_of_testBit_eq; intro t
    have hq : t = 32 * (t / 32) + t % 32 := (Nat.div_add_mod t 32).symm
    have hr : t % 32 < 32 := Nat.mod_lt t (by decide)
    have hres : ∀ i < N, (g i >>> s) &&& m < 2 ^ 32 := fun i _ => Nat.and_lt_two_pow _ hm
    rw [hq, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : t / 32 < N
    · rw [word_testBit (fun _ _ => hm) hi hr, word_testBit hres hi hr, Nat.testBit_and,
        Nat.testBit_shiftRight]
      by_cases hmt : m.testBit (t % 32)
      · have hs_lt : t % 32 + s < 32 := by
          by_contra! hge
          have hbit := congrArg (fun z : ℕ => z.testBit (t % 32)) hfit
          rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
            decide_eq_false (by omega : ¬(t % 32 < 32 - s)), Bool.and_false] at hbit
          rw [hmt] at hbit; exact Bool.false_ne_true hbit
        rw [show s + (32 * (t / 32) + t % 32) = 32 * (t / 32) + (s + t % 32) by ring,
          word_testBit hg hi (by omega), hmt, Bool.and_true]
      · simp [hmt]
    · have hge : N ≤ t / 32 := by omega
      have hbig : 32 * N ≤ 32 * (t / 32) + t % 32 :=
        le_trans (Nat.mul_le_mul_left 32 hge) (Nat.le_add_right _ _)
      rw [high_word _ (fun _ _ => hm) hbig, high_word _ hres hbig, Bool.and_false]
  have mask32 : ∀ (g : ℕ → ℕ) (m : ℕ), (∀ i < N, g i < 2 ^ 32) → m < 2 ^ 32 →
      word (2 ^ 32) N g &&& (ones32 * m) = word (2 ^ 32) N (fun i => g i &&& m) := by
    intro g m hg hm
    have hms : ones32 * m = word (2 ^ 32) N (fun _ => m) := by
      rw [ones32_eq, word_scale]; exact word_congr fun _ _ => one_mul m
    rw [hms, word_and _ _ hg (fun _ _ => hm)]
  let h := fun i => f i - ((f i >>> 1) &&& 0x55555555)
  let t := fun i => (h i &&& 0x33333333) + ((h i >>> 2) &&& 0x33333333)
  let b := fun i => (t i &&& 0x0f0f0f0f) + ((t i >>> 4) &&& 0x0f0f0f0f)
  let b1 := fun i => (b i &&& 0x00ff00ff) + ((b i >>> 8) &&& 0x00ff00ff)
  have hh_lt : ∀ i < N, h i < 2 ^ 32 := fun i hi => (Nat.sub_le _ _).trans_lt (hf i hi)
  have ht_lt : ∀ i < N, t i < 2 ^ 32 := fun i _ => by
    have : h i &&& 0x33333333 ≤ 0x33333333 := Nat.and_le_right
    have : (h i >>> 2) &&& 0x33333333 ≤ 0x33333333 := Nat.and_le_right
    dsimp [t]; omega
  have hb_lt : ∀ i < N, b i < 2 ^ 32 := fun i _ => by
    have : t i &&& 0x0f0f0f0f ≤ 0x0f0f0f0f := Nat.and_le_right
    have : (t i >>> 4) &&& 0x0f0f0f0f ≤ 0x0f0f0f0f := Nat.and_le_right
    dsimp [b]; omega
  have hb1_lt : ∀ i < N, b1 i < 2 ^ 32 := fun i _ => by
    have : b i &&& 0x00ff00ff ≤ 0x00ff00ff := Nat.and_le_right
    have : (b i >>> 8) &&& 0x00ff00ff ≤ 0x00ff00ff := Nat.and_le_right
    dsimp [b1]; omega
  unfold pop32_4x
  dsimp only
  rw [shift_and32 f 1 0x55555555 hf (by decide) (by decide) (by decide),
    word_sub _ _ _ _ (fun i _ => Nat.and_le_left.trans (Nat.shiftRight_le _ _))]
  change let t' := (word (2 ^ 32) N h &&& (ones32 * 0x33333333)) + ((word (2 ^ 32) N h >>> 2) &&& (ones32 * 0x33333333))
    let b' := (t' &&& (ones32 * 0x0f0f0f0f)) + ((t' >>> 4) &&& (ones32 * 0x0f0f0f0f))
    let b1' := (b' &&& (ones32 * 0x00ff00ff)) + ((b' >>> 8) &&& (ones32 * 0x00ff00ff))
    (b1' &&& (ones32 * 0x0000ffff)) + ((b1' >>> 16) &&& (ones32 * 0x0000ffff)) = _
  dsimp only
  rw [mask32 h 0x33333333 hh_lt (by decide),
    shift_and32 h 2 0x33333333 hh_lt (by decide) (by decide) (by decide), word_add]
  change let b' := (word (2 ^ 32) N t &&& (ones32 * 0x0f0f0f0f)) + ((word (2 ^ 32) N t >>> 4) &&& (ones32 * 0x0f0f0f0f))
    let b1' := (b' &&& (ones32 * 0x00ff00ff)) + ((b' >>> 8) &&& (ones32 * 0x00ff00ff))
    (b1' &&& (ones32 * 0x0000ffff)) + ((b1' >>> 16) &&& (ones32 * 0x0000ffff)) = _
  dsimp only
  rw [mask32 t 0x0f0f0f0f ht_lt (by decide),
    shift_and32 t 4 0x0f0f0f0f ht_lt (by decide) (by decide) (by decide), word_add]
  change let b1' := (word (2 ^ 32) N b &&& (ones32 * 0x00ff00ff)) + ((word (2 ^ 32) N b >>> 8) &&& (ones32 * 0x00ff00ff))
    (b1' &&& (ones32 * 0x0000ffff)) + ((b1' >>> 16) &&& (ones32 * 0x0000ffff)) = _
  dsimp only
  rw [mask32 b 0x00ff00ff hb_lt (by decide),
    shift_and32 b 8 0x00ff00ff hb_lt (by decide) (by decide) (by decide), word_add]
  change (word (2 ^ 32) N b1 &&& (ones32 * 0x0000ffff)) + ((word (2 ^ 32) N b1 >>> 16) &&& (ones32 * 0x0000ffff)) = _
  rw [mask32 b1 0x0000ffff hb1_lt (by decide),
    shift_and32 b1 16 0x0000ffff hb1_lt (by decide) (by decide) (by decide), word_add]
  rfl


noncomputable def cntW9 (q l e a : ℕ) : ℕ :=
  ((Ioc l e).filter (fun m => m.Coprime W9 ∧ m % q = a)).card

theorem add_mod_lt_eq {a b m : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]


theorem cntW9_le_pigeon {q l e a : ℕ} (hq : 0 < q) (hodd : Odd q) :
    cntW9 q l e a ≤ (e - l + 2 * q - 1) / (2 * q) := by
  let K := (e - l + 2 * q - 1) / (2 * q)
  unfold cntW9
  change _ ≤ K
  rw [← Finset.card_range K]
  apply Finset.card_le_card_of_injOn (fun m => (m - (l + 1)) / (2 * q))
  · intro m hm
    obtain ⟨hI, _, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hI
    apply Finset.mem_range.mpr
    dsimp only
    have hlt : m - (l + 1) < K * (2 * q) := by
      have hdiv := Nat.lt_mul_div_succ (e - l + 2 * q - 1) (by omega : 0 < 2 * q)
      have hmul : (2 * q) * (K + 1) = K * (2 * q) + 2 * q := by ring
      dsimp [K] at hmul ⊢; omega
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * q)).mpr hlt
  · intro x hx y hy heq
    obtain ⟨hIx, hxW, hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hIy, hyW, hyq⟩ := Finset.mem_filter.mp hy
    obtain ⟨hx1, _⟩ := Finset.mem_Ioc.mp hIx
    obtain ⟨hy1, _⟩ := Finset.mem_Ioc.mp hIy
    have hx_odd : x % 2 = 1 := by
      have h2 : x.Coprime 2 := Nat.Coprime.of_dvd_right (by decide : 2 ∣ W9) hxW
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero] at h2
      omega
    have hy_odd : y % 2 = 1 := by
      have h2 : y.Coprime 2 := Nat.Coprime.of_dvd_right (by decide : 2 ∣ W9) hyW
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero] at h2
      omega
    have h2q : x % (2 * q) = y % (2 * q) := by
      have hcop2q : Nat.Coprime 2 q := by
        obtain ⟨k, hk⟩ := hodd
        rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]; omega
      have hmod2 : x ≡ y [MOD 2] := by change x % 2 = y % 2; omega
      have hmodq : x ≡ y [MOD q] := by change x % q = y % q; omega
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2q).mp ⟨hmod2, hmodq⟩
    dsimp only at heq
    have hdx := Nat.div_add_mod (x - (l + 1)) (2 * q)
    have hdy := Nat.div_add_mod (y - (l + 1)) (2 * q)
    have hrem : (x - (l + 1)) % (2 * q) = (y - (l + 1)) % (2 * q) := by
      have h1 : x = (x - (l + 1)) + (l + 1) := by omega
      have h2 : y = (y - (l + 1)) + (l + 1) := by omega
      have ha : (x - (l + 1)) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
      have hb : (y - (l + 1)) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
      have hsum : ((x - (l + 1)) % (2 * q) + (l + 1) % (2 * q)) % (2 * q) =
          ((y - (l + 1)) % (2 * q) + (l + 1) % (2 * q)) % (2 * q) := by
        rw [← Nat.add_mod, ← Nat.add_mod, ← h1, ← h2]; exact h2q
      have hrl : (l + 1) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
      rw [add_mod_lt_eq ha hrl, add_mod_lt_eq hb hrl] at hsum
      split_ifs at hsum <;> omega
    have hsub_eq : x - (l + 1) = y - (l + 1) := by rw [← hdx, ← hdy, heq, hrem]
    omega


theorem cntW9_add {q l m e a : ℕ} (h1 : l ≤ m) (h2 : m ≤ e) :
    cntW9 q l m a + cntW9 q m e a = cntW9 q l e a := by
  unfold cntW9
  have hdisj : Disjoint (Ioc l m) (Ioc m e) := Finset.disjoint_left.mpr fun x hx hy => by
    have := (mem_Ioc.mp hx).2; have := (mem_Ioc.mp hy).1; omega
  have hunion : Ioc l m ∪ Ioc m e = Ioc l e := by
    ext x; simp only [mem_union, mem_Ioc]; omega
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    ← Finset.filter_union, hunion]


theorem and_shr128 {g f : ℕ → ℕ} {a : ℕ} (hg : ∀ i < NROW, g i < 2 ^ 32)
    (hf : Valid128 f) (ha : a ≤ 96) :
    W128 g &&& (W128 f >>> a) = W128 (fun i => g i &&& (f i >>> a)) := by
  have gv : Valid128 g := fun i hi => (hg i hi).trans_le (by decide)
  have rv : Valid128 (fun i => g i &&& (f i >>> a)) := fun i hi =>
    (Nat.and_le_left.trans_lt (hg i hi)).trans_le (by decide)
  unfold W128
  apply Nat.eq_of_testBit_eq; intro p
  have hq : p = 128 * (p / 128) + p % 128 := (Nat.div_add_mod p 128).symm
  have hr : p % 128 < 128 := Nat.mod_lt p (by decide)
  rw [hq, Nat.testBit_and]
  by_cases hi : p / 128 < NROW
  · rw [word_testBit gv hi hr, word_testBit rv hi hr, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hj32 : p % 128 < 32
    · rw [show a + (128 * (p / 128) + p % 128) = 128 * (p / 128) + (a + p % 128) by ring,
        word_testBit hf hi (by omega)]
    · have z : (g (p / 128)).testBit (p % 128) = false :=
        Nat.testBit_lt_two_pow ((hg _ hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [z, Bool.false_and, Bool.false_and]
  · have hge : NROW ≤ p / 128 := by omega
    have hbig : 128 * NROW ≤ 128 * (p / 128) + p % 128 :=
      le_trans (Nat.mul_le_mul_left 128 hge) (Nat.le_add_right _ _)
    rw [high_word g gv hbig, high_word _ rv hbig, Bool.false_and]


theorem pack4_32_eq {f0 f1 f2 f3 : ℕ → ℕ} :
    W128 f0 + (W128 f1 <<< 32) + (W128 f2 <<< 64) + (W128 f3 <<< 96) =
      word (2 ^ 32) (4 * NROW) (fun k =>
        if k % 4 = 0 then f0 (k / 4)
        else if k % 4 = 1 then f1 (k / 4)
        else if k % 4 = 2 then f2 (k / 4)
        else f3 (k / 4)) := by
  let inter := fun k =>
    if k % 4 = 0 then f0 (k / 4)
    else if k % 4 = 1 then f1 (k / 4)
    else if k % 4 = 2 then f2 (k / 4)
    else f3 (k / 4)
  have hsum : W128 f0 + (W128 f1 <<< 32) + (W128 f2 <<< 64) + (W128 f3 <<< 96) =
      word (2 ^ 128) NROW (fun i => f0 i + f1 i * 2 ^ 32 + f2 i * 2 ^ 64 + f3 i * 2 ^ 96) := by
    unfold W128
    rw [word_left, word_left, word_left, word_add, word_add, word_add]
    exact word_congr fun i _ => by simp only [Nat.shiftLeft_eq]
  rw [hsum]
  have hreidx : ∀ n, word (2 ^ 32) (4 * n) inter =
      word (2 ^ 128) n (fun i => inter (4 * i) + inter (4 * i + 1) * 2 ^ 32 +
        inter (4 * i + 2) * 2 ^ 64 + inter (4 * i + 3) * 2 ^ 96) := by
    intro n
    unfold word
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 4 * (n + 1) = 4 * n + 4 by ring, Finset.sum_range_add]
      conv_rhs => rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) ih ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hp : ∀ r, (2 ^ 32 : ℕ) ^ (4 * n + r) = (2 ^ 128) ^ n * (2 ^ 32) ^ r := fun r => by
        rw [pow_add, ← pow_mul, show 32 * (4 * n) = 128 * n by ring, pow_mul]
      rw [hp 0, hp 1, hp 2, hp 3]
      ring
  change _ = word (2 ^ 32) (4 * NROW) inter
  rw [hreidx NROW]
  refine word_congr fun i _ => ?_
  have e0 : inter (4 * i) = f0 i := by dsimp [inter]; simp
  have e1 : inter (4 * i + 1) = f1 i := by dsimp [inter]; simp [show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega]
  have e2 : inter (4 * i + 2) = f2 i := by dsimp [inter]; simp [show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega]
  have e3 : inter (4 * i + 3) = f3 i := by dsimp [inter]; simp [show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega]
  rw [e0, e1, e2, e3]


theorem window_count_eq (u d : ℕ) (hd : d ≤ u) (P : ℕ → Prop) [DecidablePred P] :
    ((range d).filter (fun j => P (u - j))).card = ((Ioc (u - d) u).filter P).card := by
  apply Finset.card_bij (fun j _ => u - j)
  · intro j hj
    obtain ⟨h, a⟩ := mem_filter.mp hj
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, a⟩
  · intro i hi j hj eq
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    omega
  · intro m hm
    obtain ⟨h, a⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    have eq : u - (u - m) = m := by omega
    exact ⟨u - m, mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [eq] using a⟩, eq⟩

noncomputable def mkModPat (q : ℕ) : ℕ := ∑ t ∈ range ((30 + q) / q + 1), 2 ^ (t * q)


theorem geom_pow_sum_lt {q : ℕ} (hq : 0 < q) (K : ℕ) :
    (∑ t ∈ range K, 2 ^ (t * q)) < 2 ^ (K * q) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, show (K + 1) * q = K * q + q by ring, pow_add]
    have hq2 : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    nlinarith [Nat.two_pow_pos (K * q)]


theorem testBit_add_two_pow_mul {a b k m : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).testBit m = if m < k then a.testBit m else b.testBit (m - k) := by
  by_cases hmk : m < k
  · rw [ite_eq_left hmk]
    have h1 := congrArg (fun z : ℕ => z.testBit m)
      (show (a + 2 ^ k * b) % 2 ^ k = a by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha])
    rw [Nat.testBit_mod_two_pow, decide_eq_true hmk, Bool.true_and] at h1
    exact h1
  · rw [ite_eq_right hmk]
    have h1 := congrArg (fun z : ℕ => z.testBit (m - k))
      (show (a + 2 ^ k * b) / 2 ^ k = b by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add])
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)] at h1
    exact h1


theorem geom_pow_sum_testBit {q : ℕ} (hq : 0 < q) (K m : ℕ) :
    (∑ t ∈ range K, 2 ^ (t * q)).testBit m = decide (m % q = 0 ∧ m / q < K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hlt := geom_pow_sum_lt hq K
    have hbit : ((∑ t ∈ range K, 2 ^ (t * q)) + 2 ^ (K * q)).testBit m =
        if m < K * q then (∑ t ∈ range K, 2 ^ (t * q)).testBit m else decide (m = K * q) := by
      have h1 : (∑ t ∈ range K, 2 ^ (t * q)) + 2 ^ (K * q) =
          (∑ t ∈ range K, 2 ^ (t * q)) + 2 ^ (K * q) * 1 := by ring
      rw [h1, testBit_add_two_pow_mul hlt]
      split_ifs with hmk
      · rfl
      · apply Bool.eq_iff_iff.mpr
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
        omega
    rw [hbit, ih]
    apply Bool.eq_iff_iff.mpr
    by_cases hmk : m < K * q
    · rw [ite_eq_left hmk]
      simp only [decide_eq_true_eq]
      have hdiv : m / q < K := (Nat.div_lt_iff_lt_mul hq).mpr hmk
      omega
    · rw [ite_eq_right hmk]
      simp only [decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨Nat.mul_mod_left K q, by rw [Nat.mul_div_cancel K hq]; omega⟩
      · rintro ⟨hm0, hdiv⟩
        have hge : K ≤ m / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
        have heq : m / q = K := by omega
        have hdm := Nat.div_add_mod' m q
        rw [heq, hm0, add_zero] at hdm
        exact hdm.symm


theorem modPatOk_mkModPat {q : ℕ} (hq : 0 < q) : modPatOk q (mkModPat q) := by
  intro r a j ha1
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, mkModPat, geom_pow_sum_testBit hq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hr : r.val < q := r.isLt
  have ha : a.val < q := a.isLt
  have hj : j.val < 32 := j.isLt
  constructor
  · rintro ⟨hle, hmod, _⟩
    have hsum : j.val + a.val = (a.val + j.val - r.val) + r.val := by omega
    rw [hsum, Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  · intro h
    have hle : r.val ≤ a.val + j.val := by
      have hdm := Nat.div_add_mod' (j.val + a.val) q
      rw [h] at hdm; omega
    have hmod : (a.val + j.val - r.val) % q = 0 := by
      have hdm := Nat.div_add_mod' (j.val + a.val) q
      rw [h] at hdm
      have heq : a.val + j.val - r.val = (j.val + a.val) / q * q := by omega
      rw [heq, Nat.mul_mod_left]
    have hdiv : (a.val + j.val - r.val) / q < (30 + q) / q + 1 := by
      have hle30 : a.val + j.val - r.val ≤ 30 + q := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hle30)
    exact ⟨hle, hmod, hdiv⟩


theorem modPatOk_of_eq {q pat : ℕ} (hq : 0 < q) (heq : mkModPat q = pat) : modPatOk q pat :=
  heq ▸ modPatOk_mkModPat hq


theorem extract4_eq {q pat : ℕ} {l_f e_f : ℕ → ℕ} {a0 a1 a2 a3 : ℕ}
    (hq : 3 ≤ q) (hq51 : q ≤ 52) (hodd : Odd q)
    (hpat : modPatOk q pat) (hpat_lt : ∀ r < q, pat <<< r < 2 ^ 128)
    (ha0 : 1 ≤ a0 ∧ a0 < q) (ha1 : 1 ≤ a1 ∧ a1 < q) (ha2 : 1 ≤ a2 ∧ a2 < q) (ha3 : 1 ≤ a3 ∧ a3 < q)
    (hle : ∀ i < NROW, l_f i ≤ e_f i) (hw : ∀ i < NROW, e_f i - l_f i ≤ 32) :
    extract4 (W128 (fun i => liveScalarW9 (e_f i - l_f i) (e_f i)))
      (W128 (fun i => pat <<< (e_f i % q))) a0 a1 a2 a3 =
    W128 (fun i => cntW9 q (l_f i) (e_f i) a0 + 16 * cntW9 q (l_f i) (e_f i) a1 +
      256 * cntW9 q (l_f i) (e_f i) a2 + 4096 * cntW9 q (l_f i) (e_f i) a3) := by
  have hlive_lt : ∀ i < NROW, liveScalarW9 (e_f i - l_f i) (e_f i) < 2 ^ 32 :=
    fun i hi => liveScalarW9_lt (hw i hi)
  have hmask_v : Valid128 (fun i => pat <<< (e_f i % q)) :=
    fun i _ => hpat_lt _ (Nat.mod_lt _ (by omega))
  have hhit_card : ∀ a, 1 ≤ a → a < q → ∀ i < NROW,
      pop32Scalar (liveScalarW9 (e_f i - l_f i) (e_f i) &&& ((pat <<< (e_f i % q)) >>> a)) =
        cntW9 q (l_f i) (e_f i) a := by
    intro a ha1 ha2 i hi
    have hlt32 : liveScalarW9 (e_f i - l_f i) (e_f i) &&& ((pat <<< (e_f i % q)) >>> a) < 2 ^ 32 :=
      Nat.and_le_left.trans_lt (hlive_lt i hi)
    rw [pop32Scalar_eq_card hlt32, cntW9]
    have hfilt : (range 32).filter (fun j => (liveScalarW9 (e_f i - l_f i) (e_f i) &&& ((pat <<< (e_f i % q)) >>> a)).testBit j) =
        (range (e_f i - l_f i)).filter (fun j => (e_f i - j).Coprime W9 ∧ (e_f i - j) % q = a) := by
      ext j; simp only [mem_filter, mem_range, Nat.testBit_and, Bool.and_eq_true]
      by_cases hj : j < 32
      · rw [liveScalarW9_bit hj (Nat.sub_le _ _)]
        have hpbit := hpat ⟨e_f i % q, Nat.mod_lt _ (by omega)⟩ ⟨a, ha2⟩ ⟨j, hj⟩ ha1
        dsimp only at hpbit
        rw [hpbit, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨hjd, hcop⟩, hmod⟩
          refine ⟨hjd, hcop, ?_⟩
          have hje : j ≤ e_f i := hjd.le.trans (Nat.sub_le _ _)
          have hsum : e_f i = (e_f i - j) + j := (Nat.sub_add_cancel hje).symm
          have hme : e_f i % q = ((e_f i - j) % q + j % q) % q := by
            conv_lhs => rw [hsum, Nat.add_mod]
          have hmj : (j + a) % q = (a + j % q) % q := by
            rw [Nat.add_comm, Nat.add_mod, Nat.mod_eq_of_lt ha2]
          rw [← hmod] at hme
          have h1 : (e_f i - j) % q < q := Nat.mod_lt _ (by omega)
          have h2 : j % q < q := Nat.mod_lt _ (by omega)
          have hme2 : ((e_f i - j) % q + j % q) % q = (a + j % q) % q := by
            rw [← hme, hmj]
          rw [add_mod_lt_eq h1 h2, add_mod_lt_eq ha2 h2] at hme2
          split_ifs at hme2 <;> omega
        · rintro ⟨hjd, hcop, hmod⟩
          have hje : j ≤ e_f i := hjd.le.trans (Nat.sub_le _ _)
          refine ⟨hjd.trans_le (hw i hi), ⟨hjd, hcop⟩, ?_⟩
          have hsum : e_f i = (e_f i - j) + j := (Nat.sub_add_cancel hje).symm
          conv_rhs => rw [hsum, Nat.add_mod, hmod]
          rw [Nat.add_comm, Nat.add_mod, Nat.mod_eq_of_lt ha2]
      · constructor
        · intro h; omega
        · intro h; have := hw i hi; omega
    rw [hfilt, window_count_eq (e_f i) (e_f i - l_f i) (Nat.sub_le _ _)
      (fun m => m.Coprime W9 ∧ m % q = a), Nat.sub_sub_self (hle i hi)]
  have hcnt_lt16 : ∀ a i, i < NROW → cntW9 q (l_f i) (e_f i) a < 16 := fun a i hi => by
    have h1 := cntW9_le_pigeon (q := q) (l := l_f i) (e := e_f i) (a := a) (by omega) hodd
    have h2 := hw i hi
    have h3 : (e_f i - l_f i + 2 * q - 1) / (2 * q) < 16 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  unfold extract4
  dsimp only
  rw [and_shr128 hlive_lt hmask_v (by omega), and_shr128 hlive_lt hmask_v (by omega),
    and_shr128 hlive_lt hmask_v (by omega), and_shr128 hlive_lt hmask_v (by omega),
    pack4_32_eq]
  rw [word_pop32_4x (fun k hk => by
    split_ifs <;> exact Nat.and_le_left.trans_lt (hlive_lt _ (by omega)))]
  have hrepack : word (2 ^ 32) (4 * NROW) (fun k => pop32Scalar
      (if k % 4 = 0 then liveScalarW9 (e_f (k / 4) - l_f (k / 4)) (e_f (k / 4)) &&& ((pat <<< (e_f (k / 4) % q)) >>> a0)
       else if k % 4 = 1 then liveScalarW9 (e_f (k / 4) - l_f (k / 4)) (e_f (k / 4)) &&& ((pat <<< (e_f (k / 4) % q)) >>> a1)
       else if k % 4 = 2 then liveScalarW9 (e_f (k / 4) - l_f (k / 4)) (e_f (k / 4)) &&& ((pat <<< (e_f (k / 4) % q)) >>> a2)
       else liveScalarW9 (e_f (k / 4) - l_f (k / 4)) (e_f (k / 4)) &&& ((pat <<< (e_f (k / 4) % q)) >>> a3))) =
      W128 (fun i => cntW9 q (l_f i) (e_f i) a0 + cntW9 q (l_f i) (e_f i) a1 * 2 ^ 32 +
        cntW9 q (l_f i) (e_f i) a2 * 2 ^ 64 + cntW9 q (l_f i) (e_f i) a3 * 2 ^ 96) := by
    have hcomb : W128 (fun i => cntW9 q (l_f i) (e_f i) a0) +
        (W128 (fun i => cntW9 q (l_f i) (e_f i) a1) <<< 32) +
        (W128 (fun i => cntW9 q (l_f i) (e_f i) a2) <<< 64) +
        (W128 (fun i => cntW9 q (l_f i) (e_f i) a3) <<< 96) =
        W128 (fun i => cntW9 q (l_f i) (e_f i) a0 + cntW9 q (l_f i) (e_f i) a1 * 2 ^ 32 +
          cntW9 q (l_f i) (e_f i) a2 * 2 ^ 64 + cntW9 q (l_f i) (e_f i) a3 * 2 ^ 96) := by
      unfold W128
      rw [word_left, word_left, word_left, word_add, word_add, word_add]
      exact word_congr fun i _ => by simp only [Nat.shiftLeft_eq]
    rw [← hcomb, pack4_32_eq]
    refine word_congr fun k hk => ?_
    split_ifs
    · exact hhit_card a0 ha0.1 ha0.2 (k / 4) (by omega)
    · exact hhit_card a1 ha1.1 ha1.2 (k / 4) (by omega)
    · exact hhit_card a2 ha2.1 ha2.2 (k / 4) (by omega)
    · exact hhit_card a3 ha3.1 ha3.2 (k / 4) (by omega)
  rw [hrepack]
  have hm15 : ones128 * 15 = W128 (fun _ => 2 ^ 4 - 1) := by
    rw [ones128_eq, W128, W128, word_scale]; exact word_congr fun _ _ => one_mul _
  have hv_p : Valid128 (fun i => cntW9 q (l_f i) (e_f i) a0 + cntW9 q (l_f i) (e_f i) a1 * 2 ^ 32 +
      cntW9 q (l_f i) (e_f i) a2 * 2 ^ 64 + cntW9 q (l_f i) (e_f i) a3 * 2 ^ 96) := fun i hi => by
    have c0 := hcnt_lt16 a0 i hi; have c1 := hcnt_lt16 a1 i hi
    have c2 := hcnt_lt16 a2 i hi; have c3 := hcnt_lt16 a3 i hi
    calc cntW9 q (l_f i) (e_f i) a0 + cntW9 q (l_f i) (e_f i) a1 * 2 ^ 32 +
          cntW9 q (l_f i) (e_f i) a2 * 2 ^ 64 + cntW9 q (l_f i) (e_f i) a3 * 2 ^ 96
        ≤ 15 + 15 * 2 ^ 32 + 15 * 2 ^ 64 + 15 * 2 ^ 96 := by
          gcongr <;> omega
      _ < 2 ^ 128 := by decide
  rw [hm15]
  unfold W128
  rw [word_and _ _ hv_p (fun _ _ => by decide),
    word_shift_mask (s := 32) (k := 4) _ hv_p (by decide),
    word_shift_mask (s := 64) (k := 4) _ hv_p (by decide),
    word_shift_mask (s := 96) (k := 4) _ hv_p (by decide)]
  simp only [word_left, word_add]
  refine word_congr fun i hi => ?_
  have c0 : cntW9 q (l_f i) (e_f i) a0 < 2 ^ 4 := hcnt_lt16 a0 i hi
  have c1 : cntW9 q (l_f i) (e_f i) a1 < 2 ^ 4 := hcnt_lt16 a1 i hi
  have c2 : cntW9 q (l_f i) (e_f i) a2 < 2 ^ 4 := hcnt_lt16 a2 i hi
  have c3 : cntW9 q (l_f i) (e_f i) a3 < 2 ^ 4 := hcnt_lt16 a3 i hi
  set v0 := cntW9 q (l_f i) (e_f i) a0
  set v1 := cntW9 q (l_f i) (e_f i) a1
  set v2 := cntW9 q (l_f i) (e_f i) a2
  set v3 := cntW9 q (l_f i) (e_f i) a3
  have hlow32 : v0 < 2 ^ 32 := c0.trans (by decide)
  have hlow64 : v0 + v1 * 2 ^ 32 < 2 ^ 64 := by
    calc v0 + v1 * 2 ^ 32 ≤ 15 + 15 * 2 ^ 32 := by gcongr <;> omega
      _ < 2 ^ 64 := by decide
  have hlow96 : v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 < 2 ^ 96 := by
    calc v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 ≤ 15 + 15 * 2 ^ 32 + 15 * 2 ^ 64 := by gcongr <;> omega
      _ < 2 ^ 96 := by decide
  have e0 : (v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96) &&& (2 ^ 4 - 1) = v0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod,
      show v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96 =
        v0 + 2 ^ 4 * (v1 * 2 ^ 28 + v2 * 2 ^ 60 + v3 * 2 ^ 92) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c0]
  have e1 : ((v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96) >>> 32) % 2 ^ 4 = v1 := by
    rw [Nat.shiftRight_eq_div_pow,
      show v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96 =
        v0 + 2 ^ 32 * (v1 + 2 ^ 4 * (v2 * 2 ^ 28 + v3 * 2 ^ 60)) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hlow32, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c1]
  have e2 : ((v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96) >>> 64) % 2 ^ 4 = v2 := by
    rw [Nat.shiftRight_eq_div_pow,
      show v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96 =
        (v0 + v1 * 2 ^ 32) + 2 ^ 64 * (v2 + 2 ^ 4 * (v3 * 2 ^ 28)) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlow64, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c2]
  have e3 : ((v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96) >>> 96) % 2 ^ 4 = v3 := by
    rw [Nat.shiftRight_eq_div_pow,
      show v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64 + v3 * 2 ^ 96 =
        (v0 + v1 * 2 ^ 32 + v2 * 2 ^ 64) + 2 ^ 96 * v3 by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 96), Nat.div_eq_of_lt hlow96, Nat.zero_add,
      Nat.mod_eq_of_lt c3]
  rw [e0, e1, e2, e3]
  simp only [Nat.shiftLeft_eq]; ring


theorem compactWithMasks_eq (S w n : ℕ) :
    ∀ rem d x, compactWithMasks S w d (mkCompactMasks S w n d rem) (compactN S w n d x) =
      compactN S w n (d + rem) x := by
  intro rem; induction rem with
  | zero => intro d x; rfl
  | succ rem ih =>
    intro d x
    simp only [mkCompactMasks, compactWithMasks]
    have hstep : ((compactN S w n d x &&& repW (2 * S * (1 <<< d)) (n / (2 * (1 <<< d))) ((1 <<< (w * (1 <<< d))) - 1)) |||
        ((compactN S w n d x >>> ((S - w) * (1 <<< d))) &&&
          (repW (2 * S * (1 <<< d)) (n / (2 * (1 <<< d))) ((1 <<< (w * (1 <<< d))) - 1) <<< (w * (1 <<< d))))) =
        compactN S w n (d + 1) x := by
      rw [Nat.one_shiftLeft, show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ']]; rfl
    rw [hstep, ih (d + 1) x, show d + 1 + rem = d + (rem + 1) by omega]

theorem compactWithMasks_zero (S w n d x : ℕ) :
    compactWithMasks S w 0 (mkCompactMasks S w n 0 d) x = compactN S w n d x := by
  simpa [compactN] using compactWithMasks_eq S w n d 0 x


theorem catLinear_spec (w B : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (hxs : ∀ r (hr : r < xs.length), xs[r] = word (2 ^ w) B (fun i => f (r * B + i))) :
    (catLinear (w * B) xs).1 = xs.length ∧
    (catLinear (w * B) xs).2 = word (2 ^ w) (xs.length * B) f := by
  induction xs generalizing f with
  | nil => simp [catLinear, word]
  | cons x rest ih =>
    have hR := ih (fun i => f (B + i)) (fun r hr => by
      have h1 := hxs (r + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h1
      rw [h1]; exact word_congr fun i _ => by rw [show (r + 1) * B + i = B + (r * B + i) by ring])
    have hx0 := hxs 0 (by simp)
    simp only [List.getElem_cons_zero, zero_mul, zero_add] at hx0
    simp only [catLinear, List.length_cons, hR.1, hR.2, hx0, true_and]
    rw [word_split_pw (2 ^ w) ((rest.length + 1) * B) B (Nat.le_mul_of_pos_left B (Nat.succ_pos _)) f,
      Nat.shiftLeft_eq, ← pow_mul, show (rest.length + 1) * B - B = rest.length * B by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel],
      mul_comm (word (2 ^ w) (rest.length * B) _)]


theorem catTreeAux_spec (fuel w B : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (hxs : ∀ r (hr : r < xs.length), xs[r] = word (2 ^ w) B (fun i => f (r * B + i))) :
    (catTreeAux (w * B) fuel xs).1 = xs.length ∧
    (catTreeAux (w * B) fuel xs).2 = word (2 ^ w) (xs.length * B) f := by
  induction fuel generalizing xs f with
  | zero =>
    match xs with
    | [] => simp [catTreeAux, word]
    | [x] =>
      simp only [catTreeAux, List.length_singleton, one_mul, true_and]
      have hx := hxs 0 (by simp); simpa using hx
    | x :: y :: rest =>
      simpa only [catTreeAux] using catLinear_spec w B (x :: y :: rest) f hxs
  | succ fuel ih =>
    match xs with
    | [] => simp [catTreeAux, word]
    | [x] =>
      simp only [catTreeAux, List.length_singleton, one_mul, true_and]
      have hx := hxs 0 (by simp); simpa using hx
    | x :: y :: rest =>
      let ys := x :: y :: rest
      have hlen : 2 ≤ ys.length := by simp [ys]
      let half := ys.length / 2
      have hL := ih (ys.take half) f (fun r hr => by
        have hr' : r < ys.length := by rw [List.length_take] at hr; omega
        have hget : (ys.take half)[r] = ys[r]'hr' := List.getElem_take
        rw [hget]; exact hxs r hr')
      have hR := ih (ys.drop half) (fun i => f (half * B + i)) (fun r hr => by
        have hr' : half + r < ys.length := by rw [List.length_drop] at hr; omega
        have hget : (ys.drop half)[r] = ys[half + r]'hr' := List.getElem_drop
        rw [hget, hxs (half + r) hr']
        exact word_congr fun i _ => by rw [show (half + r) * B + i = half * B + (r * B + i) by ring])
      change (catTreeAux (w * B) (fuel + 1) ys).1 = ys.length ∧
        (catTreeAux (w * B) (fuel + 1) ys).2 = word (2 ^ w) (ys.length * B) f
      have hcat : catTreeAux (w * B) (fuel + 1) ys =
          ((catTreeAux (w * B) fuel (ys.take half)).1 + (catTreeAux (w * B) fuel (ys.drop half)).1,
           (catTreeAux (w * B) fuel (ys.take half)).2 +
             ((catTreeAux (w * B) fuel (ys.drop half)).2 <<< (w * B * (catTreeAux (w * B) fuel (ys.take half)).1))) := rfl
      rw [hcat, hL.1, hL.2, hR.1, hR.2]
      have htake : (ys.take half).length = half := by rw [List.length_take]; omega
      have hdrop : (ys.drop half).length = ys.length - half := List.length_drop
      rw [htake, hdrop]
      constructor
      · omega
      · rw [word_split_pw (2 ^ w) (ys.length * B) (half * B) (Nat.mul_le_mul_right B (by dsimp [half]; omega)) f]
        rw [Nat.shiftLeft_eq, ← pow_mul, show w * B * half = w * (half * B) by ring,
          show ys.length * B - half * B = (ys.length - half) * B by rw [Nat.sub_mul],
          mul_comm (word (2 ^ w) _ _)]


theorem catTree_spec (w B : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (hxs : ∀ r (hr : r < xs.length), xs[r] = word (2 ^ w) B (fun i => f (r * B + i))) :
    (catTree (w * B) xs).1 = xs.length ∧
    (catTree (w * B) xs).2 = word (2 ^ w) (xs.length * B) f :=
  catTreeAux_spec 16 w B xs f hxs

end
end HistSieve
end F260

namespace F260
namespace CarryFreeMul
noncomputable section
open Finset PackedWord HistSieve
end
end CarryFreeMul
end F260

namespace F260
namespace ZModEngine
open Finset PackedWord
noncomputable section
theorem addN_lt {N a b : ℕ} (_ : a < 2 ^ N) (_ : b < 2 ^ N) : addN (2 ^ N) a b < 2 ^ N := by
  unfold addN; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos N)

theorem subN_lt {N a b : ℕ} (_ : a < 2 ^ N) (_ : b < 2 ^ N) : subN (2 ^ N) a b < 2 ^ N := by
  unfold subN; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos N)

theorem mulN_lt {N a b : ℕ} : mulN (2 ^ N - 1) a b < 2 ^ N := by
  unfold mulN; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos N)

theorem addN_cast {N a b : ℕ} (_ : a < 2 ^ N) (_ : b < 2 ^ N) :
    ((addN (2 ^ N) a b : ℕ) : ZMod (2 ^ N)) = (a : ZMod (2 ^ N)) + (b : ZMod (2 ^ N)) := by
  unfold addN; rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, Nat.cast_add]


theorem subN_cast {N a b : ℕ} (_ : a < 2 ^ N) (hb : b < 2 ^ N) :
    ((subN (2 ^ N) a b : ℕ) : ZMod (2 ^ N)) = (a : ZMod (2 ^ N)) - (b : ZMod (2 ^ N)) := by
  unfold subN; rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]

theorem mulN_cast {N a b : ℕ} :
    ((mulN (2 ^ N - 1) a b : ℕ) : ZMod (2 ^ N)) = (a : ZMod (2 ^ N)) * (b : ZMod (2 ^ N)) := by
  unfold mulN; rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, Nat.cast_mul]


theorem findRemAux_spec {ym cm m k : ℕ} (hk : k ≤ m)
    (hex : ∃ r < k, (ym + r * cm) % m = 0) :
    findRemAux ym cm m k < m ∧ (ym + findRemAux ym cm m k * cm) % m = 0 := by
  induction k with
  | zero => obtain ⟨r, hr, _⟩ := hex; omega
  | succ k ih =>
    unfold findRemAux
    split_ifs with h
    · exact ⟨by omega, h⟩
    · apply ih (by omega)
      obtain ⟨r, hr, hrm⟩ := hex
      by_cases hrk : r = k
      · subst hrk; exact absurd hrm h
      · exact ⟨r, by omega, hrm⟩


theorem unscaleN_eq {N a m y T : ℕ} (hm : 0 < m) (hcop : m.Coprime 2)
    (hy : (y : ZMod (2 ^ N)) = (((2 ^ a * m) * T : ℕ) : ZMod (2 ^ N)))
    (hyN : y < 2 ^ N) (hT : 2 ^ a * T < 2 ^ N) :
    unscaleN (2 ^ N) a m y = T := by
  have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
  have hmod : y % 2 ^ N = (2 ^ a * m * T) % 2 ^ N :=
    (ZMod.natCast_eq_natCast_iff' y (2 ^ a * m * T) (2 ^ N)).mp hy
  rw [Nat.mod_eq_of_lt hyN] at hmod
  have hdecomp : 2 ^ a * m * T = 2 ^ N * (2 ^ a * m * T / 2 ^ N) + y := by
    have := Nat.div_add_mod (2 ^ a * m * T) (2 ^ N); omega
  let q := 2 ^ a * m * T / 2 ^ N
  have hq_lt : q < m := by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    calc 2 ^ a * m * T = m * (2 ^ a * T) := by ring
      _ < m * 2 ^ N := Nat.mul_lt_mul_of_pos_left hT hm
  have huniq : ∀ r < m, (y + r * 2 ^ N) % m = 0 → y + r * 2 ^ N = 2 ^ a * m * T := by
    intro r hr hrm
    have hdvd_q : m ∣ y + q * 2 ^ N := ⟨2 ^ a * T, by
      show y + q * 2 ^ N = m * (2 ^ a * T); dsimp [q]; linarith⟩
    have hdvd_r : m ∣ y + r * 2 ^ N := Nat.dvd_of_mod_eq_zero hrm
    have hcopN : m.Coprime (2 ^ N) := hcop.pow_right N
    have hqr : r = q := by
      rcases le_total r q with hle | hle
      · have hd : m ∣ (q - r) * 2 ^ N := by
          have : (q - r) * 2 ^ N = (y + q * 2 ^ N) - (y + r * 2 ^ N) := by
            rw [Nat.sub_mul]; omega
          rw [this]; exact Nat.dvd_sub hdvd_q hdvd_r
        have h1 : m ∣ q - r := hcopN.dvd_of_dvd_mul_right hd
        have : q - r = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
        omega
      · have hd : m ∣ (r - q) * 2 ^ N := by
          have : (r - q) * 2 ^ N = (y + r * 2 ^ N) - (y + q * 2 ^ N) := by
            rw [Nat.sub_mul]; omega
          rw [this]; exact Nat.dvd_sub hdvd_r hdvd_q
        have h1 : m ∣ r - q := hcopN.dvd_of_dvd_mul_right hd
        have : r - q = 0 := Nat.eq_zero_of_dvd_of_lt h1 (lt_of_le_of_lt (Nat.sub_le r q) hr)
        omega
    subst hqr; dsimp [q]; linarith
  have hdiv_eq : ∀ r < m, (y + r * 2 ^ N) % m = 0 → ((y + r * 2 ^ N) / m) >>> a = T := by
    intro r hr hrm
    rw [huniq r hr hrm, show 2 ^ a * m * T = m * (2 ^ a * T) by ring,
      Nat.mul_div_cancel_left _ hm, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
  unfold unscaleN
  dsimp only
  split_ifs with hm1 hym
  · subst hm1
    have h0 := huniq 0 (by omega) (by rw [zero_mul, add_zero, Nat.mod_one])
    simp only [zero_mul, add_zero, mul_one] at h0
    rw [h0, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
  · have h0 := hdiv_eq 0 hm (by rw [zero_mul, add_zero]; exact hym)
    rwa [zero_mul, add_zero] at h0
  · have hmod_equiv : ∀ r, (y % m + r * (2 ^ N % m)) % m = (y + r * 2 ^ N) % m := fun r => by
      conv_rhs => rw [Nat.add_mod, Nat.mul_mod]
      conv_lhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
    have hex : ∃ r < m, (y % m + r * (2 ^ N % m)) % m = 0 := by
      refine ⟨q, hq_lt, ?_⟩
      rw [hmod_equiv q, Nat.mod_eq_zero_of_dvd]
      exact ⟨2 ^ a * T, by dsimp [q]; linarith⟩
    obtain ⟨hr_lt, hr_mod⟩ := findRemAux_spec le_rfl hex
    rw [hmod_equiv] at hr_mod
    exact hdiv_eq _ hr_lt hr_mod


structure Bilin {ι R : Type} [CommRing R] (M : (ι → R) → (ι → R) → (ι → R)) : Prop where
  blAddL : ∀ F G H i, M (fun j => F j + G j) H i = M F H i + M G H i
  blAddR : ∀ F G H i, M F (fun j => G j + H j) i = M F G i + M F H i
  blSubL : ∀ F G H i, M (fun j => F j - G j) H i = M F H i - M G H i
  blSubR : ∀ F G H i, M F (fun j => G j - H j) i = M F G i - M F H i
  comm  : ∀ F G i, M F G i = M G F i

noncomputable def prodCyc {ι R : Type} [CommRing R] (m : ℕ) (M : (ι → R) → (ι → R) → (ι → R))
    (F G : ℕ × ι → R) (p : ℕ × ι) : R :=
  ∑ d ∈ range m, M (fun j => F (d, j)) (fun j => G ((p.1 + m - d) % m, j)) p.2


theorem bilin_prodCyc {ι R : Type} [CommRing R] {m : ℕ} {M : (ι → R) → (ι → R) → (ι → R)}
    (hM : Bilin M) : Bilin (prodCyc m M) where
  blAddL F G H p := by
    simp only [prodCyc, hM.blAddL, Finset.sum_add_distrib]
  blAddR F G H p := by
    simp only [prodCyc, hM.blAddR, Finset.sum_add_distrib]
  blSubL F G H p := by
    simp only [prodCyc, hM.blSubL, Finset.sum_sub_distrib]
  blSubR F G H p := by
    simp only [prodCyc, hM.blSubR, Finset.sum_sub_distrib]
  comm F G p := by
    unfold prodCyc
    refine Finset.sum_bij (fun d _ => (p.1 + m - d) % m) ?_ ?_ ?_ ?_
    · intro d hd; exact mem_range.mpr (Nat.mod_lt _ (by have := mem_range.mp hd; omega))
    · intro d1 hd1 d2 hd2 heq
      have h1 := mem_range.mp hd1; have h2 := mem_range.mp hd2
      have hm : 0 < m := by omega
      have hsub : (p.1 + m - d1) % m = (p.1 + m - d2) % m := heq
      have ha : (p.1 % m + m - d1) % m = (p.1 % m + m - d2) % m := by
        have e1 : p.1 + m - d1 = m * (p.1 / m) + (p.1 % m + m - d1) := by
          have := Nat.div_add_mod p.1 m; omega
        have e2 : p.1 + m - d2 = m * (p.1 / m) + (p.1 % m + m - d2) := by
          have := Nat.div_add_mod p.1 m; omega
        rw [e1, e2, Nat.mul_add_mod, Nat.mul_add_mod] at hsub; exact hsub
      have hp : p.1 % m < m := Nat.mod_lt _ hm
      have hsimp : ∀ x < m, (p.1 % m + m - x) % m = if x ≤ p.1 % m then p.1 % m - x else p.1 % m + m - x := fun x hx => by
        split_ifs with cx
        · rw [show p.1 % m + m - x = m + (p.1 % m - x) by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hsimp d1 h1, hsimp d2 h2] at ha
      split_ifs at ha <;> omega
    · intro e he
      have he' := mem_range.mp he; have hm : 0 < m := by omega
      refine ⟨(p.1 + m - e) % m, mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
      have hp : p.1 % m < m := Nat.mod_lt _ hm
      have e2 : ∀ x < m, (p.1 + m - x) % m = if x ≤ p.1 % m then p.1 % m - x else p.1 % m + m - x := fun x hx => by
        have h : p.1 + m - x = m * (p.1 / m) + (p.1 % m + m - x) := by have := Nat.div_add_mod p.1 m; omega
        rw [h, Nat.mul_add_mod]
        split_ifs with cx
        · rw [show p.1 % m + m - x = m + (p.1 % m - x) by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        · exact Nat.mod_eq_of_lt (by omega)
      rw [e2 _ (Nat.mod_lt _ hm), e2 e he']
      split_ifs <;> omega
    · intro d hd
      have hd' := mem_range.mp hd
      have hm : 0 < m := by omega
      have hp : p.1 % m < m := Nat.mod_lt _ hm
      have hinv : (p.1 + m - (p.1 + m - d) % m) % m = d := by
        have e2 : ∀ x < m, (p.1 + m - x) % m = if x ≤ p.1 % m then p.1 % m - x else p.1 % m + m - x := fun x hx => by
          have h : p.1 + m - x = m * (p.1 / m) + (p.1 % m + m - x) := by have := Nat.div_add_mod p.1 m; omega
          rw [h, Nat.mul_add_mod]
          split_ifs with cx
          · rw [show p.1 % m + m - x = m + (p.1 % m - x) by omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          · exact Nat.mod_eq_of_lt (by omega)
        rw [e2 _ (Nat.mod_lt _ hm), e2 d hd']
        split_ifs <;> omega
      rw [hinv, hM.comm]


structure AlgSpec {α ι R : Type} [CommRing R] (O : ROps α)
    (M : (ι → R) → (ι → R) → (ι → R)) where
  valid : α → Prop
  rep   : α → (ι → R) → Prop
  rep_congr : ∀ {x F G}, (∀ i, F i = G i) → rep x F → rep x G
  okAdd : ∀ {x y F G}, valid x → valid y → rep x F → rep y G →
    valid (O.add x y) ∧ rep (O.add x y) (fun i => F i + G i)
  okSub : ∀ {x y F G}, valid x → valid y → rep x F → rep y G →
    valid (O.sub x y) ∧ rep (O.sub x y) (fun i => F i - G i)
  okMul : ∀ {x y F G}, valid x → valid y → rep x F → rep y G →
    valid (O.mul x y) ∧ rep (O.mul x y) (M F G)
  okSq  : ∀ {x F}, valid x → rep x F →
    valid (O.sq x) ∧ rep (O.sq x) (M F F)


structure GRSpec {α ι : Type} (N : ℕ) (dom : ι → Prop)
    (M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)))
    (G : GroupRing α ι) extends AlgSpec G.ops M where
  scaleO_pos : 0 < G.scaleO
  scaleO_odd : G.scaleO.Coprime 2
  fwd_ok : ∀ {f : ι → ℕ} {F : ι → ZMod (2 ^ N)},
    (∀ i, dom i → f i < 2 ^ N ∧ (f i : ZMod (2 ^ N)) = F i) →
    valid (G.fwd f) ∧ rep (G.fwd f) F
  inv_ok : ∀ {x F i}, valid x → rep x F → dom i →
    G.inv x i < 2 ^ N ∧
    (G.inv x i : ZMod (2 ^ N)) = ((2 ^ G.scale2 * G.scaleO : ℕ) : ZMod (2 ^ N)) * F i

noncomputable def mulUnit {R : Type} [CommRing R] (F G : Unit → R) (_ : Unit) : R := F () * G ()

theorem bilin_unit {R : Type} [CommRing R] : Bilin (@mulUnit R _) where
  blAddL _ _ _ _ := by simp [mulUnit, add_mul]
  blAddR _ _ _ _ := by simp [mulUnit, mul_add]
  blSubL _ _ _ _ := by simp [mulUnit, sub_mul]
  blSubR _ _ _ _ := by simp [mulUnit, mul_sub]
  comm  _ _ _   := by simp [mulUnit, mul_comm]


noncomputable def grUnitSpec (N : ℕ) : GRSpec N (fun _ : Unit => True) mulUnit (grUnit (2 ^ N) (2 ^ N - 1)) where
  valid x := x < 2 ^ N
  rep x F := (x : ZMod (2 ^ N)) = F ()
  rep_congr h hx := hx.trans (h ())
  okAdd hx hy hrx hry := ⟨addN_lt hx hy, by dsimp [grUnit]; rw [addN_cast hx hy, hrx, hry]⟩
  okSub hx hy hrx hry := ⟨subN_lt hx hy, by dsimp [grUnit]; rw [subN_cast hx hy, hrx, hry]⟩
  okMul _ _ hrx hry := ⟨mulN_lt, by dsimp [grUnit]; rw [mulN_cast, hrx, hry]; rfl⟩
  okSq _ hrx := ⟨mulN_lt, by dsimp [grUnit]; rw [mulN_cast, hrx]; rfl⟩
  scaleO_pos := Nat.one_pos
  scaleO_odd := Nat.coprime_one_left 2
  fwd_ok hf := hf () trivial
  inv_ok hx hrx _ := ⟨hx, by simpa [grUnit] using hrx⟩


noncomputable def liftC2Spec {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G) :
    GRSpec N (fun p => p.1 < 2 ∧ dom p.2) (prodCyc 2 M) (liftC2 G) where
  valid x := S.valid x.1 ∧ S.valid x.2
  rep x F := S.rep x.1 (fun j => F (0, j) + F (1, j)) ∧ S.rep x.2 (fun j => F (0, j) - F (1, j))
  rep_congr h hx := ⟨S.rep_congr (fun j => by rw [h, h]) hx.1, S.rep_congr (fun j => by rw [h, h]) hx.2⟩
  okAdd hx hy hrx hry :=
    ⟨⟨(S.okAdd hx.1 hy.1 hrx.1 hry.1).1, (S.okAdd hx.2 hy.2 hrx.2 hry.2).1⟩,
     ⟨S.rep_congr (fun j => by ring) (S.okAdd hx.1 hy.1 hrx.1 hry.1).2,
      S.rep_congr (fun j => by ring) (S.okAdd hx.2 hy.2 hrx.2 hry.2).2⟩⟩
  okSub hx hy hrx hry :=
    ⟨⟨(S.okSub hx.1 hy.1 hrx.1 hry.1).1, (S.okSub hx.2 hy.2 hrx.2 hry.2).1⟩,
     ⟨S.rep_congr (fun j => by ring) (S.okSub hx.1 hy.1 hrx.1 hry.1).2,
      S.rep_congr (fun j => by ring) (S.okSub hx.2 hy.2 hrx.2 hry.2).2⟩⟩
  okMul hx hy hrx hry := by
    have h1 := S.okMul hx.1 hy.1 hrx.1 hry.1
    have h2 := S.okMul hx.2 hy.2 hrx.2 hry.2
    refine ⟨⟨h1.1, h2.1⟩, S.rep_congr (fun j => ?_) h1.2, S.rep_congr (fun j => ?_) h2.2⟩
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; rw [hM.blAddL, hM.blAddR, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; rw [hM.blSubL, hM.blSubR, hM.blSubR]; ring
  okSq hx hrx := by
    have h1 := S.okSq hx.1 hrx.1
    have h2 := S.okSq hx.2 hrx.2
    refine ⟨⟨h1.1, h2.1⟩, S.rep_congr (fun j => ?_) h1.2, S.rep_congr (fun j => ?_) h2.2⟩
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; rw [hM.blAddL, hM.blAddR, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; rw [hM.blSubL, hM.blSubR, hM.blSubR]; ring
  scaleO_pos := S.scaleO_pos
  scaleO_odd := S.scaleO_odd
  fwd_ok hf := by
    have h0 := S.fwd_ok (fun j hj => hf (0, j) ⟨Nat.zero_lt_two, hj⟩)
    have h1 := S.fwd_ok (fun j hj => hf (1, j) ⟨Nat.one_lt_two, hj⟩)
    exact ⟨⟨(S.okAdd h0.1 h1.1 h0.2 h1.2).1, (S.okSub h0.1 h1.1 h0.2 h1.2).1⟩,
           ⟨(S.okAdd h0.1 h1.1 h0.2 h1.2).2, (S.okSub h0.1 h1.1 h0.2 h1.2).2⟩⟩
  inv_ok {x F p} hx hrx hp := by
    obtain ⟨hp1, hp2⟩ := hp
    dsimp only [liftC2]
    rcases (by omega : p.1 = 0 ∨ p.1 = 1) with h0 | h1
    · rw [ite_eq_left h0]
      have ha := S.okAdd hx.1 hx.2 hrx.1 hrx.2
      have hi := S.inv_ok ha.1 ha.2 hp2
      refine ⟨hi.1, ?_⟩; rw [hi.2, show p = (0, p.2) from Prod.ext h0 rfl, pow_succ]; push_cast; ring
    · rw [ite_eq_right (by omega : p.1 ≠ 0)]
      have hs := S.okSub hx.1 hx.2 hrx.1 hrx.2
      have hi := S.inv_ok hs.1 hs.2 hp2
      refine ⟨hi.1, ?_⟩; rw [hi.2, show p = (1, p.2) from Prod.ext h1 rfl, pow_succ]; push_cast; ring


noncomputable def liftC3Spec {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G) :
    GRSpec N (fun p => p.1 < 3 ∧ dom p.2) (prodCyc 3 M) (liftC3 G) where
  valid x := S.valid x.1 ∧ S.valid x.2.1 ∧ S.valid x.2.2
  rep x F :=
    S.rep x.1 (fun j => F (0, j) + F (1, j) + F (2, j)) ∧
    S.rep x.2.1 (fun j => F (0, j) - F (2, j)) ∧
    S.rep x.2.2 (fun j => F (1, j) - F (2, j))
  rep_congr h hx :=
    ⟨S.rep_congr (fun j => by rw [h, h, h]) hx.1,
     S.rep_congr (fun j => by rw [h, h]) hx.2.1,
     S.rep_congr (fun j => by rw [h, h]) hx.2.2⟩
  okAdd hx hy hrx hry :=
    ⟨⟨(S.okAdd hx.1 hy.1 hrx.1 hry.1).1,
      (S.okAdd hx.2.1 hy.2.1 hrx.2.1 hry.2.1).1,
      (S.okAdd hx.2.2 hy.2.2 hrx.2.2 hry.2.2).1⟩,
     ⟨S.rep_congr (fun j => by ring) (S.okAdd hx.1 hy.1 hrx.1 hry.1).2,
      S.rep_congr (fun j => by ring) (S.okAdd hx.2.1 hy.2.1 hrx.2.1 hry.2.1).2,
      S.rep_congr (fun j => by ring) (S.okAdd hx.2.2 hy.2.2 hrx.2.2 hry.2.2).2⟩⟩
  okSub hx hy hrx hry :=
    ⟨⟨(S.okSub hx.1 hy.1 hrx.1 hry.1).1,
      (S.okSub hx.2.1 hy.2.1 hrx.2.1 hry.2.1).1,
      (S.okSub hx.2.2 hy.2.2 hrx.2.2 hry.2.2).1⟩,
     ⟨S.rep_congr (fun j => by ring) (S.okSub hx.1 hy.1 hrx.1 hry.1).2,
      S.rep_congr (fun j => by ring) (S.okSub hx.2.1 hy.2.1 hrx.2.1 hry.2.1).2,
      S.rep_congr (fun j => by ring) (S.okSub hx.2.2 hy.2.2 hrx.2.2 hry.2.2).2⟩⟩
  okMul hx hy hrx hry := by
    have hb := S.okMul hx.1 hy.1 hrx.1 hry.1
    have hxx := S.okMul hx.2.1 hy.2.1 hrx.2.1 hry.2.1
    have hyy := S.okMul hx.2.2 hy.2.2 hrx.2.2 hry.2.2
    have hsx := S.okAdd hx.2.1 hx.2.2 hrx.2.1 hrx.2.2
    have hsy := S.okAdd hy.2.1 hy.2.2 hry.2.1 hry.2.2
    have hs := S.okMul hsx.1 hsy.1 hsx.2 hsy.2
    have hyy2 := S.okAdd hyy.1 hyy.1 hyy.2 hyy.2
    have hre := S.okSub hxx.1 hyy.1 hxx.2 hyy.2
    have him1 := S.okSub hs.1 hxx.1 hs.2 hxx.2
    have him := S.okSub him1.1 hyy2.1 him1.2 hyy2.2
    refine ⟨⟨hb.1, hre.1, him.1⟩, S.rep_congr (fun j => ?_) hb.2,
      S.rep_congr (fun j => ?_) hre.2, S.rep_congr (fun j => ?_) him.2⟩
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blSubL, hM.blSubR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR, hM.blSubL, hM.blSubR]; ring
  okSq {x F} hx hrx := by
    have hb := S.okSq hx.1 hrx.1
    have hs := S.okAdd hx.2.1 hx.2.2 hrx.2.1 hrx.2.2
    have hd := S.okSub hx.2.1 hx.2.2 hrx.2.1 hrx.2.2
    have hre := S.okMul hs.1 hd.1 hs.2 hd.2
    have h2a := S.okAdd hx.2.1 hx.2.1 hrx.2.1 hrx.2.1
    have h2ab := S.okSub h2a.1 hx.2.2 h2a.2 hrx.2.2
    have him := S.okMul hx.2.2 h2ab.1 hrx.2.2 h2ab.2
    refine ⟨⟨hb.1, hre.1, him.1⟩, S.rep_congr (fun j => ?_) hb.2,
      S.rep_congr (fun j => ?_) hre.2, S.rep_congr (fun j => ?_) him.2⟩
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR, hM.blSubL, hM.blSubR]
      rw [hM.comm (fun k => F (1, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (2, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (2, k)) (fun k => F (1, k)) j]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR, hM.blSubL, hM.blSubR]
      rw [hM.comm (fun k => F (1, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (2, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (2, k)) (fun k => F (1, k)) j]; ring
  scaleO_pos := by dsimp [liftC3]; have := S.scaleO_pos; omega
  scaleO_odd := Nat.Coprime.mul_left (by decide) S.scaleO_odd
  fwd_ok hf := by
    have h0 := S.fwd_ok (fun j hj => hf (0, j) ⟨by show 0 < 3; decide, hj⟩)
    have h1 := S.fwd_ok (fun j hj => hf (1, j) ⟨by show 1 < 3; decide, hj⟩)
    have h2 := S.fwd_ok (fun j hj => hf (2, j) ⟨by show 2 < 3; decide, hj⟩)
    have hab := S.okAdd h0.1 h1.1 h0.2 h1.2
    have habc := S.okAdd hab.1 h2.1 hab.2 h2.2
    have hac := S.okSub h0.1 h2.1 h0.2 h2.2
    have hbc := S.okSub h1.1 h2.1 h1.2 h2.2
    exact ⟨⟨habc.1, hac.1, hbc.1⟩, habc.2, hac.2, hbc.2⟩
  inv_ok {x F p} hx hrx hp := by
    obtain ⟨hp1, hp2⟩ := hp
    dsimp only [liftC3]
    rcases (by omega : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) with h0 | h1 | h2
    · rw [ite_eq_left h0]
      have h2x := S.okAdd hx.2.1 hx.2.1 hrx.2.1 hrx.2.1
      have ha := S.okAdd hx.1 h2x.1 hrx.1 h2x.2
      have hs := S.okSub ha.1 hx.2.2 ha.2 hrx.2.2
      have hi := S.inv_ok hs.1 hs.2 hp2
      refine ⟨hi.1, ?_⟩; rw [hi.2, show p = (0, p.2) from Prod.ext h0 rfl]; push_cast; ring
    · rw [ite_eq_right (by omega : p.1 ≠ 0), ite_eq_left h1]
      have h2y := S.okAdd hx.2.2 hx.2.2 hrx.2.2 hrx.2.2
      have ha := S.okAdd hx.1 h2y.1 hrx.1 h2y.2
      have hs := S.okSub ha.1 hx.2.1 ha.2 hrx.2.1
      have hi := S.inv_ok hs.1 hs.2 hp2
      refine ⟨hi.1, ?_⟩; rw [hi.2, show p = (1, p.2) from Prod.ext h1 rfl]; push_cast; ring
    · rw [ite_eq_right (by omega : p.1 ≠ 0), ite_eq_right (by omega : p.1 ≠ 1)]
      have hs1 := S.okSub hx.1 hx.2.1 hrx.1 hrx.2.1
      have hs := S.okSub hs1.1 hx.2.2 hs1.2 hrx.2.2
      have hi := S.inv_ok hs.1 hs.2 hp2
      refine ⟨hi.1, ?_⟩; rw [hi.2, show p = (2, p.2) from Prod.ext h2 rfl]; push_cast; ring


noncomputable def liftC4Spec {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G) :
    GRSpec N (fun p => p.1 < 4 ∧ dom p.2) (prodCyc 4 M) (liftC4 G) where
  valid x := S.valid x.1 ∧ S.valid x.2.1 ∧ S.valid x.2.2.1 ∧ S.valid x.2.2.2
  rep x F :=
    S.rep x.1 (fun j => (F (0, j) + F (2, j)) + (F (1, j) + F (3, j))) ∧
    S.rep x.2.1 (fun j => (F (0, j) + F (2, j)) - (F (1, j) + F (3, j))) ∧
    S.rep x.2.2.1 (fun j => F (0, j) - F (2, j)) ∧
    S.rep x.2.2.2 (fun j => F (1, j) - F (3, j))
  rep_congr h hx :=
    ⟨S.rep_congr (fun j => by rw [h, h, h, h]) hx.1,
     S.rep_congr (fun j => by rw [h, h, h, h]) hx.2.1,
     S.rep_congr (fun j => by rw [h, h]) hx.2.2.1,
     S.rep_congr (fun j => by rw [h, h]) hx.2.2.2⟩
  okAdd hx hy hrx hry :=
    ⟨⟨(S.okAdd hx.1 hy.1 hrx.1 hry.1).1,
      (S.okAdd hx.2.1 hy.2.1 hrx.2.1 hry.2.1).1,
      (S.okAdd hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1).1,
      (S.okAdd hx.2.2.2 hy.2.2.2 hrx.2.2.2 hry.2.2.2).1⟩,
     ⟨S.rep_congr (fun j => by ring) (S.okAdd hx.1 hy.1 hrx.1 hry.1).2,
      S.rep_congr (fun j => by ring) (S.okAdd hx.2.1 hy.2.1 hrx.2.1 hry.2.1).2,
      S.rep_congr (fun j => by ring) (S.okAdd hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1).2,
      S.rep_congr (fun j => by ring) (S.okAdd hx.2.2.2 hy.2.2.2 hrx.2.2.2 hry.2.2.2).2⟩⟩
  okSub hx hy hrx hry :=
    ⟨⟨(S.okSub hx.1 hy.1 hrx.1 hry.1).1,
      (S.okSub hx.2.1 hy.2.1 hrx.2.1 hry.2.1).1,
      (S.okSub hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1).1,
      (S.okSub hx.2.2.2 hy.2.2.2 hrx.2.2.2 hry.2.2.2).1⟩,
     ⟨S.rep_congr (fun j => by ring) (S.okSub hx.1 hy.1 hrx.1 hry.1).2,
      S.rep_congr (fun j => by ring) (S.okSub hx.2.1 hy.2.1 hrx.2.1 hry.2.1).2,
      S.rep_congr (fun j => by ring) (S.okSub hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1).2,
      S.rep_congr (fun j => by ring) (S.okSub hx.2.2.2 hy.2.2.2 hrx.2.2.2 hry.2.2.2).2⟩⟩
  okMul hx hy hrx hry := by
    have hp := S.okMul hx.1 hy.1 hrx.1 hry.1
    have hn := S.okMul hx.2.1 hy.2.1 hrx.2.1 hry.2.1
    have hxx := S.okMul hx.2.2.1 hy.2.2.1 hrx.2.2.1 hry.2.2.1
    have hyy := S.okMul hx.2.2.2 hy.2.2.2 hrx.2.2.2 hry.2.2.2
    have hsx := S.okAdd hx.2.2.1 hx.2.2.2 hrx.2.2.1 hrx.2.2.2
    have hsy := S.okAdd hy.2.2.1 hy.2.2.2 hry.2.2.1 hry.2.2.2
    have hs := S.okMul hsx.1 hsy.1 hsx.2 hsy.2
    have hre := S.okSub hxx.1 hyy.1 hxx.2 hyy.2
    have him1 := S.okSub hs.1 hxx.1 hs.2 hxx.2
    have him := S.okSub him1.1 hyy.1 him1.2 hyy.2
    refine ⟨⟨hp.1, hn.1, hre.1, him.1⟩, S.rep_congr (fun j => ?_) hp.2,
      S.rep_congr (fun j => ?_) hn.2, S.rep_congr (fun j => ?_) hre.2,
      S.rep_congr (fun j => ?_) him.2⟩
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blSubL, hM.blSubR, hM.blAddL, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blSubL, hM.blSubR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR, hM.blSubL, hM.blSubR]; ring
  okSq {x F} hx hrx := by
    have hp := S.okSq hx.1 hrx.1
    have hn := S.okSq hx.2.1 hrx.2.1
    have ha := S.okAdd hx.2.2.1 hx.2.2.2 hrx.2.2.1 hrx.2.2.2
    have hs := S.okSub hx.2.2.1 hx.2.2.2 hrx.2.2.1 hrx.2.2.2
    have hre := S.okMul ha.1 hs.1 ha.2 hs.2
    have hxy := S.okMul hx.2.2.1 hx.2.2.2 hrx.2.2.1 hrx.2.2.2
    have him := S.okAdd hxy.1 hxy.1 hxy.2 hxy.2
    refine ⟨⟨hp.1, hn.1, hre.1, him.1⟩, S.rep_congr (fun j => ?_) hp.2,
      S.rep_congr (fun j => ?_) hn.2, S.rep_congr (fun j => ?_) hre.2,
      S.rep_congr (fun j => ?_) him.2⟩
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blSubL, hM.blSubR, hM.blAddL, hM.blAddR]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blAddL, hM.blAddR, hM.blSubL, hM.blSubR]
      rw [hM.comm (fun k => F (1, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (3, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (2, k)) (fun k => F (1, k)) j,
          hM.comm (fun k => F (3, k)) (fun k => F (2, k)) j]; ring
    · simp only [prodCyc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; simp only [hM.blSubL, hM.blSubR]
      rw [hM.comm (fun k => F (1, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (3, k)) (fun k => F (0, k)) j,
          hM.comm (fun k => F (2, k)) (fun k => F (1, k)) j,
          hM.comm (fun k => F (3, k)) (fun k => F (2, k)) j]; ring
  scaleO_pos := S.scaleO_pos
  scaleO_odd := S.scaleO_odd
  fwd_ok hf := by
    have h0 := S.fwd_ok (fun j hj => hf (0, j) ⟨by show 0 < 4; decide, hj⟩)
    have h1 := S.fwd_ok (fun j hj => hf (1, j) ⟨by show 1 < 4; decide, hj⟩)
    have h2 := S.fwd_ok (fun j hj => hf (2, j) ⟨by show 2 < 4; decide, hj⟩)
    have h3 := S.fwd_ok (fun j hj => hf (3, j) ⟨by show 3 < 4; decide, hj⟩)
    have hs0 := S.okAdd h0.1 h2.1 h0.2 h2.2
    have hs1 := S.okAdd h1.1 h3.1 h1.2 h3.2
    have hp := S.okAdd hs0.1 hs1.1 hs0.2 hs1.2
    have hn := S.okSub hs0.1 hs1.1 hs0.2 hs1.2
    have hd0 := S.okSub h0.1 h2.1 h0.2 h2.2
    have hd1 := S.okSub h1.1 h3.1 h1.2 h3.2
    exact ⟨⟨hp.1, hn.1, hd0.1, hd1.1⟩, hp.2, hn.2, hd0.2, hd1.2⟩
  inv_ok {x F p} hx hrx hp := by
    obtain ⟨hp1, hp2⟩ := hp
    dsimp only [liftC4]
    have hp2_pow : 2 ^ (G.scale2 + 2) = 4 * 2 ^ G.scale2 := by rw [pow_add]; ring
    rcases (by omega : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3) with h0 | h1 | h2 | h3
    · rw [ite_eq_left h0]
      have ha := S.okAdd hx.1 hx.2.1 hrx.1 hrx.2.1
      have h2x := S.okAdd hx.2.2.1 hx.2.2.1 hrx.2.2.1 hrx.2.2.1
      have hr := S.okAdd ha.1 h2x.1 ha.2 h2x.2
      have hi := S.inv_ok hr.1 hr.2 hp2
      refine ⟨hi.1, ?_⟩
      rw [hi.2, show p = (0, p.2) from Prod.ext h0 rfl, hp2_pow]; push_cast; ring
    · rw [ite_eq_right (by omega : p.1 ≠ 0), ite_eq_left h1]
      have hs := S.okSub hx.1 hx.2.1 hrx.1 hrx.2.1
      have h2y := S.okAdd hx.2.2.2 hx.2.2.2 hrx.2.2.2 hrx.2.2.2
      have hr := S.okAdd hs.1 h2y.1 hs.2 h2y.2
      have hi := S.inv_ok hr.1 hr.2 hp2
      refine ⟨hi.1, ?_⟩
      rw [hi.2, show p = (1, p.2) from Prod.ext h1 rfl, hp2_pow]; push_cast; ring
    · rw [ite_eq_right (by omega : p.1 ≠ 0), ite_eq_right (by omega : p.1 ≠ 1), ite_eq_left h2]
      have ha := S.okAdd hx.1 hx.2.1 hrx.1 hrx.2.1
      have h2x := S.okAdd hx.2.2.1 hx.2.2.1 hrx.2.2.1 hrx.2.2.1
      have hr := S.okSub ha.1 h2x.1 ha.2 h2x.2
      have hi := S.inv_ok hr.1 hr.2 hp2
      refine ⟨hi.1, ?_⟩
      rw [hi.2, show p = (2, p.2) from Prod.ext h2 rfl, hp2_pow]; push_cast; ring
    · rw [ite_eq_right (by omega : p.1 ≠ 0), ite_eq_right (by omega : p.1 ≠ 1), ite_eq_right (by omega : p.1 ≠ 2)]
      have hs := S.okSub hx.1 hx.2.1 hrx.1 hrx.2.1
      have h2y := S.okAdd hx.2.2.2 hx.2.2.2 hrx.2.2.2 hrx.2.2.2
      have hr := S.okSub hs.1 h2y.1 hs.2 h2y.2
      have hi := S.inv_ok hr.1 hr.2 hp2
      refine ⟨hi.1, ?_⟩
      rw [hi.2, show p = (3, p.2) from Prod.ext h3 rfl, hp2_pow]; push_cast; ring


noncomputable def mulI {R : Type} [CommRing R] {ι : Type} (M : (ι → R) → (ι → R) → (ι → R))
    (F G : ℕ × ι → R) (p : ℕ × ι) : R :=
  if p.1 = 0 then M (fun j => F (0, j)) (fun j => G (0, j)) p.2 - M (fun j => F (1, j)) (fun j => G (1, j)) p.2
  else M (fun j => F (0, j)) (fun j => G (1, j)) p.2 + M (fun j => F (1, j)) (fun j => G (0, j)) p.2


noncomputable def liftISpec {α ι : Type} {N : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hM : Bilin M) {G : GroupRing α ι} (S : GRSpec N dom M G) :
    GRSpec N (fun p => p.1 < 2 ∧ dom p.2) (mulI M) (liftI G) where
  valid x := S.valid x.1 ∧ S.valid x.2
  rep x F := S.rep x.1 (fun j => F (0, j)) ∧ S.rep x.2 (fun j => F (1, j))
  rep_congr h hx := ⟨S.rep_congr (fun j => h (0, j)) hx.1, S.rep_congr (fun j => h (1, j)) hx.2⟩
  okAdd hx hy hrx hry :=
    ⟨⟨(S.okAdd hx.1 hy.1 hrx.1 hry.1).1, (S.okAdd hx.2 hy.2 hrx.2 hry.2).1⟩,
     (S.okAdd hx.1 hy.1 hrx.1 hry.1).2, (S.okAdd hx.2 hy.2 hrx.2 hry.2).2⟩
  okSub hx hy hrx hry :=
    ⟨⟨(S.okSub hx.1 hy.1 hrx.1 hry.1).1, (S.okSub hx.2 hy.2 hrx.2 hry.2).1⟩,
     (S.okSub hx.1 hy.1 hrx.1 hry.1).2, (S.okSub hx.2 hy.2 hrx.2 hry.2).2⟩
  okMul hx hy hrx hry := by
    have hxx := S.okMul hx.1 hy.1 hrx.1 hry.1
    have hyy := S.okMul hx.2 hy.2 hrx.2 hry.2
    have hsx := S.okAdd hx.1 hx.2 hrx.1 hrx.2
    have hsy := S.okAdd hy.1 hy.2 hry.1 hry.2
    have hs := S.okMul hsx.1 hsy.1 hsx.2 hsy.2
    have hre := S.okSub hxx.1 hyy.1 hxx.2 hyy.2
    have him1 := S.okSub hs.1 hxx.1 hs.2 hxx.2
    have him := S.okSub him1.1 hyy.1 him1.2 hyy.2
    refine ⟨⟨hre.1, him.1⟩, S.rep_congr (fun j => by simp only [mulI, ↓reduceIte]) hre.2,
      S.rep_congr (fun j => by simp only [mulI, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hM.blAddL, hM.blAddR]; ring) him.2⟩
  okSq {x F} hx hrx := by
    have ha := S.okAdd hx.1 hx.2 hrx.1 hrx.2
    have hs := S.okSub hx.1 hx.2 hrx.1 hrx.2
    have hre := S.okMul ha.1 hs.1 ha.2 hs.2
    have hxy := S.okMul hx.1 hx.2 hrx.1 hrx.2
    have him := S.okAdd hxy.1 hxy.1 hxy.2 hxy.2
    refine ⟨⟨hre.1, him.1⟩,
      S.rep_congr (fun j => by
        simp only [mulI, ↓reduceIte, hM.blAddL, hM.blSubR]
        rw [hM.comm (fun k => F (1, k)) (fun k => F (0, k)) j]; ring) hre.2,
      S.rep_congr (fun j => by
        simp only [mulI, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [hM.comm (fun k => F (1, k)) (fun k => F (0, k)) j]) him.2⟩
  scaleO_pos := S.scaleO_pos
  scaleO_odd := S.scaleO_odd
  fwd_ok hf :=
    ⟨⟨(S.fwd_ok (fun j hj => hf (0, j) ⟨by show 0 < 2; decide, hj⟩)).1,
      (S.fwd_ok (fun j hj => hf (1, j) ⟨by show 1 < 2; decide, hj⟩)).1⟩,
     (S.fwd_ok (fun j hj => hf (0, j) ⟨by show 0 < 2; decide, hj⟩)).2,
     (S.fwd_ok (fun j hj => hf (1, j) ⟨by show 1 < 2; decide, hj⟩)).2⟩
  inv_ok {x F p} hx hrx hp := by
    obtain ⟨hp1, hp2⟩ := hp
    dsimp only [liftI]
    rcases (by omega : p.1 = 0 ∨ p.1 = 1) with h0 | h1
    · rw [ite_eq_left h0]
      have hi := S.inv_ok hx.1 hrx.1 hp2
      exact ⟨hi.1, by rw [hi.2, show p = (0, p.2) from Prod.ext h0 rfl]⟩
    · rw [ite_eq_right (by omega : p.1 ≠ 0)]
      have hi := S.inv_ok hx.2 hrx.2 hp2
      exact ⟨hi.1, by rw [hi.2, show p = (1, p.2) from Prod.ext h1 rfl]⟩


noncomputable def cyc1 {R : Type} [CommRing R] (m : ℕ) (F G : ℕ → R) (c : ℕ) : R :=
  ∑ d ∈ range m, F d * G ((c + m - d) % m)

theorem bilin_cyc1 {R : Type} [CommRing R] (m : ℕ) : Bilin (@cyc1 R _ m) where
  blAddL F G H c := by simp only [cyc1, add_mul, Finset.sum_add_distrib]
  blAddR F G H c := by simp only [cyc1, mul_add, Finset.sum_add_distrib]
  blSubL F G H c := by simp only [cyc1, sub_mul, Finset.sum_sub_distrib]
  blSubR F G H c := by simp only [cyc1, mul_sub, Finset.sum_sub_distrib]
  comm F G c := by
    have h := (bilin_prodCyc (m := m) (@bilin_unit R _)).comm (fun p => F p.1) (fun p => G p.1) (c, ())
    simpa [prodCyc, mulUnit, cyc1] using h


theorem packKron_eq (S : ℕ) (xs : List ℕ) :
    ∀ base, packKron S base xs = (2 ^ S) ^ base * word (2 ^ S) xs.length (fun i => xs.getD i 0) := by
  induction xs with
  | nil => intro base; simp [packKron, word]
  | cons a rest ih =>
    intro base
    simp only [packKron, ih (base + 1), List.length_cons]
    unfold word
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, Nat.shiftLeft_eq,
      pow_succ, pow_mul, mul_add]
    have h2 : ∑ x ∈ range rest.length, (2 ^ S) ^ base * (rest.getD x 0 * ((2 ^ S) ^ x * 2 ^ S)) =
        (2 ^ S) ^ base * 2 ^ S * ∑ x ∈ range rest.length, rest.getD x 0 * (2 ^ S) ^ x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    conv_rhs => rw [Finset.mul_sum, h2]
    ring

theorem unpackKron_length (S mask rem i p : ℕ) :
    (unpackKron S mask rem i p).length = rem := by
  induction rem generalizing i with
  | zero => rfl
  | succ rem ih => simp [unpackKron, ih]


theorem unpackKron_getD (S mask rem i p k : ℕ) (hk : k < rem) :
    (unpackKron S mask rem i p).getD k 0 = (p >>> (S * (i + k))) &&& mask := by
  induction rem generalizing i k with
  | zero => omega
  | succ rem ih =>
    cases k with
    | zero => simp [unpackKron]
    | succ k =>
      simp only [unpackKron, List.getD_cons_succ]
      rw [ih (i + 1) k (by omega), show i + 1 + k = i + (k + 1) by omega]


theorem listAddN_spec {N m : ℕ} {a b : List ℕ} (ha : a.length = m) (hb : b.length = m)
    (hva : ∀ i < m, a.getD i 0 < 2 ^ N) (hvb : ∀ i < m, b.getD i 0 < 2 ^ N) :
    (listAddN (2 ^ N) a b).length = m ∧
    ∀ i < m, (listAddN (2 ^ N) a b).getD i 0 < 2 ^ N ∧
      ((listAddN (2 ^ N) a b).getD i 0 : ZMod (2 ^ N)) = (a.getD i 0 : ZMod (2 ^ N)) + (b.getD i 0 : ZMod (2 ^ N)) := by
  unfold listAddN
  refine ⟨by simp [ha, hb], fun i hi => ?_⟩
  have hget : (List.zipWith (addN (2 ^ N)) a b).getD i 0 = addN (2 ^ N) (a.getD i 0) (b.getD i 0) := by
    rw [List.getD_eq_getElem _ _ (by simp [ha, hb, hi]), List.getElem_zipWith,
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [hget]
  exact ⟨addN_lt (hva i hi) (hvb i hi), addN_cast (hva i hi) (hvb i hi)⟩


theorem listSubN_spec {N m : ℕ} {a b : List ℕ} (ha : a.length = m) (hb : b.length = m)
    (hva : ∀ i < m, a.getD i 0 < 2 ^ N) (hvb : ∀ i < m, b.getD i 0 < 2 ^ N) :
    (listSubN (2 ^ N) a b).length = m ∧
    ∀ i < m, (listSubN (2 ^ N) a b).getD i 0 < 2 ^ N ∧
      ((listSubN (2 ^ N) a b).getD i 0 : ZMod (2 ^ N)) = (a.getD i 0 : ZMod (2 ^ N)) - (b.getD i 0 : ZMod (2 ^ N)) := by
  unfold listSubN
  refine ⟨by simp [ha, hb], fun i hi => ?_⟩
  have hget : (List.zipWith (subN (2 ^ N)) a b).getD i 0 = subN (2 ^ N) (a.getD i 0) (b.getD i 0) := by
    rw [List.getD_eq_getElem _ _ (by simp [ha, hb, hi]), List.getElem_zipWith,
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [hget]
  exact ⟨subN_lt (hva i hi) (hvb i hi), subN_cast (hva i hi) (hvb i hi)⟩


theorem mul2K_spec {N a0 a1 b0 b1 : ℕ}
    (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) (hb0 : b0 < 2 ^ N) (hb1 : b1 < 2 ^ N) :
    let r := mul2K (2 ^ N) (2 ^ N - 1) a0 a1 b0 b1
    (r.1 < 2 ^ N ∧ r.2.1 < 2 ^ N ∧ r.2.2 < 2 ^ N) ∧
    ((r.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b0 ∧
     (r.2.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b1 + a1 * b0 ∧
     (r.2.2 : ZMod (2 ^ N)) = (a1 : ZMod (2 ^ N)) * b1) := by
  dsimp only [mul2K]
  have hp0 : mulN (2 ^ N - 1) a0 b0 < 2 ^ N := mulN_lt
  have hp2 : mulN (2 ^ N - 1) a1 b1 < 2 ^ N := mulN_lt
  have hs : mulN (2 ^ N - 1) (addN (2 ^ N) a0 a1) (addN (2 ^ N) b0 b1) < 2 ^ N := mulN_lt
  refine ⟨⟨hp0, subN_lt (subN_lt hs hp0) hp2, hp2⟩, mulN_cast, ?_, mulN_cast⟩
  rw [subN_cast (subN_lt hs hp0) hp2, subN_cast hs hp0, mulN_cast, mulN_cast, mulN_cast,
      addN_cast ha0 ha1, addN_cast hb0 hb1]
  ring


theorem mul3K_spec {N a0 a1 a2 b0 b1 b2 : ℕ}
    (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) (ha2 : a2 < 2 ^ N)
    (hb0 : b0 < 2 ^ N) (hb1 : b1 < 2 ^ N) (hb2 : b2 < 2 ^ N) :
    let r := mul3K (2 ^ N) (2 ^ N - 1) a0 a1 a2 b0 b1 b2
    (r.1 < 2 ^ N ∧ r.2.1 < 2 ^ N ∧ r.2.2.1 < 2 ^ N ∧ r.2.2.2.1 < 2 ^ N ∧ r.2.2.2.2 < 2 ^ N) ∧
    ((r.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b0 ∧
     (r.2.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b1 + a1 * b0 ∧
     (r.2.2.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b2 + a1 * b1 + a2 * b0 ∧
     (r.2.2.2.1 : ZMod (2 ^ N)) = (a1 : ZMod (2 ^ N)) * b2 + a2 * b1 ∧
     (r.2.2.2.2 : ZMod (2 ^ N)) = (a2 : ZMod (2 ^ N)) * b2) := by
  dsimp only [mul3K]
  have hp0 : mulN (2 ^ N - 1) a0 b0 < 2 ^ N := mulN_lt
  have hp1 : mulN (2 ^ N - 1) a1 b1 < 2 ^ N := mulN_lt
  have hp2 : mulN (2 ^ N - 1) a2 b2 < 2 ^ N := mulN_lt
  have h01 : mulN (2 ^ N - 1) (addN (2 ^ N) a0 a1) (addN (2 ^ N) b0 b1) < 2 ^ N := mulN_lt
  have h02 : mulN (2 ^ N - 1) (addN (2 ^ N) a0 a2) (addN (2 ^ N) b0 b2) < 2 ^ N := mulN_lt
  have h12 : mulN (2 ^ N - 1) (addN (2 ^ N) a1 a2) (addN (2 ^ N) b1 b2) < 2 ^ N := mulN_lt
  refine ⟨⟨hp0, subN_lt (subN_lt h01 hp0) hp1, addN_lt (subN_lt (subN_lt h02 hp0) hp2) hp1,
           subN_lt (subN_lt h12 hp1) hp2, hp2⟩, mulN_cast, ?_, ?_, ?_, mulN_cast⟩
  · rw [subN_cast (subN_lt h01 hp0) hp1, subN_cast h01 hp0, mulN_cast, mulN_cast, mulN_cast,
        addN_cast ha0 ha1, addN_cast hb0 hb1]; ring
  · rw [addN_cast (subN_lt (subN_lt h02 hp0) hp2) hp1, subN_cast (subN_lt h02 hp0) hp2,
        subN_cast h02 hp0, mulN_cast, mulN_cast, mulN_cast, mulN_cast,
        addN_cast ha0 ha2, addN_cast hb0 hb2]; ring
  · rw [subN_cast (subN_lt h12 hp1) hp2, subN_cast h12 hp1, mulN_cast, mulN_cast, mulN_cast,
        addN_cast ha1 ha2, addN_cast hb1 hb2]; ring


theorem mul4K_spec {N a0 a1 a2 a3 b0 b1 b2 b3 : ℕ}
    (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) (ha2 : a2 < 2 ^ N) (ha3 : a3 < 2 ^ N)
    (hb0 : b0 < 2 ^ N) (hb1 : b1 < 2 ^ N) (hb2 : b2 < 2 ^ N) (hb3 : b3 < 2 ^ N) :
    let r := mul4K (2 ^ N) (2 ^ N - 1) a0 a1 a2 a3 b0 b1 b2 b3
    (r.1 < 2 ^ N ∧ r.2.1 < 2 ^ N ∧ r.2.2.1 < 2 ^ N ∧ r.2.2.2.1 < 2 ^ N ∧
     r.2.2.2.2.1 < 2 ^ N ∧ r.2.2.2.2.2.1 < 2 ^ N ∧ r.2.2.2.2.2.2 < 2 ^ N) ∧
    ((r.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b0 ∧
     (r.2.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b1 + a1 * b0 ∧
     (r.2.2.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b2 + a1 * b1 + a2 * b0 ∧
     (r.2.2.2.1 : ZMod (2 ^ N)) = (a0 : ZMod (2 ^ N)) * b3 + a1 * b2 + a2 * b1 + a3 * b0 ∧
     (r.2.2.2.2.1 : ZMod (2 ^ N)) = (a1 : ZMod (2 ^ N)) * b3 + a2 * b2 + a3 * b1 ∧
     (r.2.2.2.2.2.1 : ZMod (2 ^ N)) = (a2 : ZMod (2 ^ N)) * b3 + a3 * b2 ∧
     (r.2.2.2.2.2.2 : ZMod (2 ^ N)) = (a3 : ZMod (2 ^ N)) * b3) := by
  dsimp only [mul4K]
  have ⟨⟨hl0, hl1, hl2⟩, cl0, cl1, cl2⟩ := mul2K_spec ha0 ha1 hb0 hb1
  have ⟨⟨hh0, hh1, hh2⟩, ch0, ch1, ch2⟩ := mul2K_spec ha2 ha3 hb2 hb3
  have ⟨⟨hm0, hm1, hm2⟩, cm0, cm1, cm2⟩ := mul2K_spec
    (addN_lt ha0 ha2) (addN_lt ha1 ha3) (addN_lt hb0 hb2) (addN_lt hb1 hb3)
  refine ⟨⟨hl0, hl1, addN_lt hl2 (subN_lt (subN_lt hm0 hl0) hh0), subN_lt (subN_lt hm1 hl1) hh1,
           addN_lt (subN_lt (subN_lt hm2 hl2) hh2) hh0, hh1, hh2⟩, cl0, cl1, ?_, ?_, ?_, ch1, ch2⟩
  · rw [addN_cast hl2 (subN_lt (subN_lt hm0 hl0) hh0), subN_cast (subN_lt hm0 hl0) hh0,
        subN_cast hm0 hl0, cl2, cm0, cl0, ch0, addN_cast ha0 ha2, addN_cast hb0 hb2]; ring
  · rw [subN_cast (subN_lt hm1 hl1) hh1, subN_cast hm1 hl1, cm1, cl1, ch1,
        addN_cast ha0 ha2, addN_cast ha1 ha3, addN_cast hb0 hb2, addN_cast hb1 hb3]; ring
  · rw [addN_cast (subN_lt (subN_lt hm2 hl2) hh2) hh0, subN_cast (subN_lt hm2 hl2) hh2,
        subN_cast hm2 hl2, cm2, cl2, ch2, ch0, addN_cast ha1 ha3, addN_cast hb1 hb3]; ring


end
end ZModEngine
end F260
