import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Mathlib.Algebra.BigOperators.NatAntidiagonal
section
namespace CutSound.ChainR
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard
def TR (h w m V : ℕ) (X : ℤ) : Prop := (V : ℤ) ≡ X [ZMOD (2:ℤ)^(2*h*w*m)]
def pW (h w m : ℕ) : ℕ := 2^(2*h*w*m)
def lmW (h w m : ℕ) : ℕ := 2^(2*h*w*m) - 1
def msW (h w m : ℕ) : ℕ := packed (2*h*w) m (fun _ => Pilot.ChainH.patBias h w)
def cdW (h w m : ℕ) : ℕ := packed (2*h*w) m (fun _ => Pilot.ChainH.patCd h w)
def kW (h w m : ℕ) : ℕ := 2^(2*h*w*m) - cdW h w m
theorem tr_mul {h w m V W : ℕ} {X Y : ℤ} (hv : TR h w m V X) (hu : TR h w m W Y) :
    TR h w m (V * W) (X * Y) := by
  unfold TR at *
  rw [Nat.cast_mul]
  exact Int.ModEq.mul hv hu
theorem tr_add {h w m V W : ℕ} {X Y : ℤ} (hv : TR h w m V X) (hu : TR h w m W Y) :
    TR h w m (V + W) (X + Y) := by
  unfold TR at *
  rw [Nat.cast_add]
  exact Int.ModEq.add hv hu
theorem tr_mono {h w m m' V : ℕ} {X : ℤ} (hm : m' ≤ m) (hv : TR h w m V X) : TR h w m' V X := by
  unfold TR at *
  exact Int.ModEq.of_dvd (pow_dvd_pow 2 (Nat.mul_le_mul_left (2*h*w) hm)) hv
theorem tr_congr {h w m V : ℕ} {X Y : ℤ} (hv : TR h w m V X) (e : X ≡ Y [ZMOD (2:ℤ)^(2*h*w*m)]) :
    TR h w m V Y :=
  Int.ModEq.trans hv e
theorem tr_low {h w m m' V : ℕ} {X : ℤ} (hm : m' ≤ m) (hv : TR h w m V X) :
    TR h w m' (V &&& lmW h w m') X := by
  have hm2 : ((2^(2*h*w*m') : ℕ) : ℤ) = (2:ℤ)^(2*h*w*m') := by push_cast; ring
  have h1 : ((Nat.mod V (2^(2*h*w*m')) : ℕ) : ℤ) = Int.emod (V : ℤ) (((2^(2*h*w*m') : ℕ)) : ℤ) :=
    Int.natCast_mod V (2^(2*h*w*m'))
  have e : V &&& lmW h w m' = Nat.mod V (2^(2*h*w*m')) := by
    unfold lmW
    rw [← lowMask_eq, and_lowMask]
  unfold TR
  rw [e, h1, hm2]
  exact (Int.mod_modEq _ _).trans (tr_mono hm hv)
theorem tr_subp {h w m A Z : ℕ} {X Y : ℤ} (hA : TR h w m A X) (hZ : TR h w m Z Y) :
    TR h w m ((A + pW h w m) - (Z &&& lmW h w m)) (X - Y) := by
  have hz := tr_low (le_refl m) hZ
  have hlt : Z &&& lmW h w m < pW h w m := by
    unfold lmW pW
    rw [← lowMask_eq, and_lowMask]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp : ((pW h w m : ℕ) : ℤ) ≡ 0 [ZMOD (2:ℤ)^(2*h*w*m)] := by
    unfold pW
    push_cast
    exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  unfold TR at *
  rw [Nat.cast_sub (show Z &&& lmW h w m ≤ A + pW h w m by omega), Nat.cast_add]
  have hs := (Int.ModEq.add hA hp).sub hz
  rw [add_zero] at hs
  exact hs
theorem lword_congr {R : Type*} [CommSemiring R] (B : R) (h m : ℕ) {G D G' D' : ℕ → ℕ → R}
    (hG : ∀ l < m, ∀ s < h, G l s = G' l s) (hD : ∀ l < m, ∀ s < h, D l s = D' l s) :
    lword B h m G D = lword B h m G' D' := by
  unfold lword
  apply gword_congr
  intro l hl
  show lane2 B h (G l) (D l) = lane2 B h (G' l) (D' l)
  unfold lane2
  rw [gword_congr B h (hG l hl), gword_congr B h (hD l hl)]
theorem lword_cast (h w m : ℕ) (G D : ℕ → ℕ → ℕ) :
    ((lword (2^w) h m G D : ℕ) : ℤ) =
      lword ((2:ℤ)^w) h m (fun l s => (G l s : ℤ)) (fun l s => (D l s : ℤ)) := by
  simp [lword, lane2, gword]
theorem lane2_lt (h w : ℕ) (G D : ℕ → ℕ) (hG : ∀ s < h, G s < 2^w) (hD : ∀ s < h, D s < 2^w) :
    lane2 (2^w) h G D < 2^(2*h*w) := by
  have h1 : word (2^w) h G < (2^w)^h := word_bound _ _ _ (Nat.two_pow_pos w) hG
  have h2 : word (2^w) h D < (2^w)^h := word_bound _ _ _ (Nat.two_pow_pos w) hD
  have e2 : (2:ℕ)^(2*h*w) = (2^w)^h * (2^w)^h := by ring
  show word (2^w) h G + (2^w)^h * word (2^w) h D < 2^(2*h*w)
  rw [e2]
  calc word (2^w) h G + (2^w)^h * word (2^w) h D
      < (2^w)^h + (2^w)^h * word (2^w) h D := Nat.add_lt_add_right h1 _
    _ = (2^w)^h * (word (2^w) h D + 1) := by ring
    _ ≤ (2^w)^h * (2^w)^h := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h2)
theorem lword_lt (h w m : ℕ) (G D : ℕ → ℕ → ℕ) (hG : ∀ l < m, ∀ s < h, G l s < 2^w)
    (hD : ∀ l < m, ∀ s < h, D l s < 2^w) : lword (2^w) h m G D < 2^(2*h*w*m) := by
  have hQ : ((2:ℕ)^w)^(2*h) = 2^(2*h*w) := by rw [← pow_mul, Nat.mul_comm w (2*h)]
  have e : lword (2^w) h m G D = packed (2*h*w) m (fun l => lane2 (2^w) h (G l) (D l)) := by
    unfold lword
    rw [hQ]
    rfl
  rw [e]
  exact packed_lt _ _ _ (fun l hl => lane2_lt h w (G l) (D l) (hG l hl) (hD l hl))
theorem lword_trunc (h w : ℕ) {m N : ℕ} (hm : m ≤ N) (G D : ℕ → ℕ → ℤ) :
    lword ((2:ℤ)^w) h N G D ≡ lword ((2:ℤ)^w) h m G D [ZMOD (2:ℤ)^(2*h*w*m)] := by
  have e : ∀ n, lword ((2:ℤ)^w) h n G D =
      gword ((2:ℤ)^(2*h*w)) n (fun l => lane2 ((2:ℤ)^w) h (G l) (D l)) := by
    intro n
    unfold lword
    rw [← pow_mul, Nat.mul_comm w (2*h)]
  rw [e N, e m]
  exact ChainUW.gword_trunc (2*h*w) hm _
theorem enc_trunc (h w : ℕ) {m N : ℕ} (hm : m ≤ N) (a : ℕ → ℕ → ℤ) :
    enc ((2:ℤ)^w) h N a ≡ enc ((2:ℤ)^w) h m a [ZMOD (2:ℤ)^(2*h*w*m)] := by
  rw [enc_eq_lword ((2:ℤ)^w) h N a, enc_eq_lword ((2:ℤ)^w) h m a]
  exact lword_trunc h w hm _ _
theorem prod_lanes (h w m La Lb : ℕ) (a b : ℕ → ℕ → ℤ) :
    enc ((2:ℤ)^w) h La a * (enc ((2:ℤ)^w) h Lb b * (((2:ℤ)^w)^h + 1)) ≡
      lword ((2:ℤ)^w) h m (fgar h (ucv h La Lb a b)) (fdat h (ucv h La Lb a b)) [ZMOD (2:ℤ)^(2*h*w*m)] := by
  rw [prod_fold_ext ((2:ℤ)^w) h La Lb (max m (La + Lb + 2)) a b (Nat.le_max_right _ _)]
  exact lword_trunc h w (Nat.le_max_left _ _) _ _
theorem cm_cast (h w : ℕ) : ((Pilot.ChainH.cm h w : ℕ) : ℤ) = ((2:ℤ)^w)^h + 1 := by
  have e : Pilot.ChainH.cm h w = (2^w)^h + 1 := cm_eq h w
  rw [e]
  norm_num
theorem tr_cm (h w m : ℕ) : TR h w m (Pilot.ChainH.cm h w) (((2:ℤ)^w)^h + 1) := by
  unfold TR
  rw [cm_cast]
  try exact Int.ModEq.refl _
theorem patBias_eq (h w : ℕ) (hw : 0 < w) :
    Pilot.ChainH.patBias h w = lane2 (2^w) h (fun _ => 2^(w-1)) (fun _ => 2^(w-1)) := by
  show ones w (2 * h) <<< (w - 1) = _
  rw [Nat.shiftLeft_eq, constant_eq w (2*h) _ hw, show 2 * h = h + h by omega]
  exact word_split (2^w) h h (fun _ => 2^(w-1))
theorem patCd_eq (h w : ℕ) (hw : 0 < w) :
    Pilot.ChainH.patCd h w = lane2 (2^w) h (fun _ => 0) (fun _ => 2^(w-1)) := by
  show (ones w h <<< (w - 1)) <<< (h * w) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, constant_eq w h _ hw]
  unfold lane2
  rw [gword_zero, zero_add, ← pow_mul, Nat.mul_comm w h]
  exact Nat.mul_comm _ _
theorem half_lt (w : ℕ) (hw : 0 < w) : (2:ℕ)^(w-1) < 2^w := Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem patBias_lt (h w : ℕ) (hw : 0 < w) : Pilot.ChainH.patBias h w < 2^(2*h*w) := by
  rw [patBias_eq h w hw]
  exact lane2_lt h w _ _ (fun _ _ => half_lt w hw) (fun _ _ => half_lt w hw)
theorem patCd_lt (h w : ℕ) (hw : 0 < w) : Pilot.ChainH.patCd h w < 2^(2*h*w) := by
  rw [patCd_eq h w hw]
  exact lane2_lt h w _ _ (fun _ _ => Nat.two_pow_pos w) (fun _ _ => half_lt w hw)
theorem msW_lword (h w m : ℕ) (hw : 0 < w) :
    msW h w m = lword (2^w) h m (fun _ _ => 2^(w-1)) (fun _ _ => 2^(w-1)) := by
  have hQ : ((2:ℕ)^w)^(2*h) = 2^(2*h*w) := by rw [← pow_mul, Nat.mul_comm w (2*h)]
  unfold msW lword
  rw [patBias_eq h w hw, hQ]
  rfl
theorem cdW_lword (h w m : ℕ) (hw : 0 < w) :
    cdW h w m = lword (2^w) h m (fun _ _ => 0) (fun _ _ => 2^(w-1)) := by
  have hQ : ((2:ℕ)^w)^(2*h) = 2^(2*h*w) := by rw [← pow_mul, Nat.mul_comm w (2*h)]
  unfold cdW lword
  rw [patCd_eq h w hw, hQ]
  rfl
theorem msW_cast (h w m : ℕ) (hw : 0 < w) :
    ((msW h w m : ℕ) : ℤ) = lword ((2:ℤ)^w) h m (fun _ _ => (2:ℤ)^(w-1)) (fun _ _ => (2:ℤ)^(w-1)) := by
  rw [msW_lword h w m hw, lword_cast]
  apply lword_congr <;> intro l _ s _ <;> norm_num
theorem cdW_cast (h w m : ℕ) (hw : 0 < w) :
    ((cdW h w m : ℕ) : ℤ) = enc ((2:ℤ)^w) h m (fun _ _ => (2:ℤ)^(w-1)) := by
  rw [cdW_lword h w m hw, lword_cast, enc_eq_lword]
  apply lword_congr <;> intro l _ s _ <;> norm_num
theorem msW_mod {h w m M : ℕ} (hw : 0 < w) (hm : m ≤ M) : Nat.mod (msW h w M) (2^(2*h*w*m)) = msW h w m := by
  unfold msW
  have e := (split_word (2*h*w) m (M - m) (fun _ => Pilot.ChainH.patBias h w)
    (fun _ _ => patBias_lt h w hw)).1
  rw [show m + (M - m) = M by omega] at e
  exact e
def bz (w : ℕ) (D : ℕ → ℕ → ℤ) (l s : ℕ) : ℕ := (D l s + 2^(w-1)).toNat
def SB (h w m : ℕ) (G D : ℕ → ℕ → ℤ) : Prop :=
  ∀ l < m, ∀ s < h, (-(2:ℤ)^(w-1) ≤ G l s ∧ G l s < 2^(w-1)) ∧ (-(2:ℤ)^(w-1) ≤ D l s ∧ D l s < 2^(w-1))
theorem sb_low {h w m : ℕ} {G D : ℕ → ℕ → ℤ} (hS : SB h w m G D) : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D l s :=
  fun l hl s hs => (hS l hl s hs).2.1
theorem bz_cast {w : ℕ} {D : ℕ → ℕ → ℤ} {l s : ℕ} (h : -(2:ℤ)^(w-1) ≤ D l s) :
    ((bz w D l s : ℕ) : ℤ) = D l s + 2^(w-1) :=
  biased_cast w (D l) s h
theorem bz_lt {w : ℕ} (hw : 0 < w) {D : ℕ → ℕ → ℤ} {l s : ℕ} (h1 : -(2:ℤ)^(w-1) ≤ D l s)
    (h2 : D l s < 2^(w-1)) : bz w D l s < 2^w :=
  biased_lt w hw (D l) s h1 h2
theorem enc_bz_cast {h w m : ℕ} {D : ℕ → ℕ → ℤ} (hD : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D l s) :
    ((enc (2^w) h m (bz w D) : ℕ) : ℤ) =
      enc ((2:ℤ)^w) h m D + enc ((2:ℤ)^w) h m (fun _ _ => (2:ℤ)^(w-1)) := by
  rw [enc_eq_lword ((2:ℕ)^w) h m (bz w D), lword_cast, enc_eq_lword ((2:ℤ)^w) h m D,
    enc_eq_lword ((2:ℤ)^w) h m (fun _ _ => (2:ℤ)^(w-1)), lword_add]
  apply lword_congr
  · intro l _ s _
    norm_num
  · intro l hl s hs
    exact bz_cast (hD l hl s hs)
theorem bias_twos {h w m F : ℕ} {D : ℕ → ℕ → ℤ} (hw : 0 < w) (hF : F = enc (2^w) h m (bz w D))
    (hD : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D l s) :
    TR h w m (F + kW h w m) (enc ((2:ℤ)^w) h m D) := by
  have hcd : cdW h w m ≤ 2^(2*h*w*m) := by
    unfold cdW
    exact le_of_lt (packed_lt _ _ _ (fun _ _ => patCd_lt h w hw))
  unfold TR kW
  rw [Nat.cast_add, Nat.cast_sub hcd, hF, enc_bz_cast hD, cdW_cast h w m hw]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-1, ?_⟩
  push_cast
  ring
theorem fold_signed {h w m V MS : ℕ} {G D : ℕ → ℕ → ℤ} (hw : 0 < w) (hh : 0 < h)
    (hV : TR h w m V (lword ((2:ℤ)^w) h m G D)) (hS : SB h w m G D)
    (hMS : Nat.mod MS (2^(2*h*w*m)) = msW h w m) :
    (V + MS) &&& ChainG.mhW h w m = enc (2^w) h m (bz w D) := by
  have fG : ∀ l < m, ∀ s < h, bz w G l s < 2^w :=
    fun l hl s hs => bz_lt hw (hS l hl s hs).1.1 (hS l hl s hs).1.2
  have fD : ∀ l < m, ∀ s < h, bz w D l s < 2^w :=
    fun l hl s hs => bz_lt hw (hS l hl s hs).2.1 (hS l hl s hs).2.2
  have hL : ((lword (2^w) h m (bz w G) (bz w D) : ℕ) : ℤ) =
      lword ((2:ℤ)^w) h m G D + lword ((2:ℤ)^w) h m (fun _ _ => (2:ℤ)^(w-1)) (fun _ _ => (2:ℤ)^(w-1)) := by
    rw [lword_cast, lword_add]
    apply lword_congr
    · intro l hl s hs
      exact bz_cast (hS l hl s hs).1.1
    · intro l hl s hs
      exact bz_cast (hS l hl s hs).2.1
  have hm : ((2^(2*h*w*m) : ℕ) : ℤ) = (2:ℤ)^(2*h*w*m) := by push_cast; ring
  have hMS' : (MS : ℤ) ≡ lword ((2:ℤ)^w) h m (fun _ _ => (2:ℤ)^(w-1)) (fun _ _ => (2:ℤ)^(w-1))
      [ZMOD (2:ℤ)^(2*h*w*m)] := by
    rw [← msW_cast h w m hw, ← hMS]
    have e1 : ((Nat.mod MS (2^(2*h*w*m)) : ℕ) : ℤ) = Int.emod (MS : ℤ) (((2^(2*h*w*m) : ℕ)) : ℤ) :=
      Int.natCast_mod MS (2^(2*h*w*m))
    rw [e1, hm]
    exact (Int.mod_modEq _ _).symm
  have hc : ((V + MS : ℕ) : ℤ) ≡ ((lword (2^w) h m (bz w G) (bz w D) : ℕ) : ℤ) [ZMOD (2:ℤ)^(2*h*w*m)] := by
    rw [hL, Nat.cast_add]
    exact Int.ModEq.add hV hMS'
  have hlt : lword (2^w) h m (bz w G) (bz w D) < 2^(2*h*w*m) := lword_lt h w m _ _ fG fD
  have hmod : Nat.mod (V + MS) (2^(2*h*w*m)) = lword (2^w) h m (bz w G) (bz w D) := by
    have e1 : ((Nat.mod (V + MS) (2^(2*h*w*m)) : ℕ) : ℤ) =
        Int.emod ((V + MS : ℕ) : ℤ) (((2^(2*h*w*m) : ℕ)) : ℤ) := Int.natCast_mod _ _
    rw [hm] at e1
    have e2 : Int.emod ((V + MS : ℕ) : ℤ) ((2:ℤ)^(2*h*w*m)) =
        Int.emod ((lword (2^w) h m (bz w G) (bz w D) : ℕ) : ℤ) ((2:ℤ)^(2*h*w*m)) := hc
    have h1 : ((Nat.mod (V + MS) (2^(2*h*w*m)) : ℕ) : ℤ) = ((lword (2^w) h m (bz w G) (bz w D) : ℕ) : ℤ) := by
      rw [e1, e2]
      apply Int.emod_eq_of_lt
      · positivity
      · rw [← hm]; exact_mod_cast hlt
    exact_mod_cast h1
  have hmh : ChainG.mhW h w m < 2^(2*h*w*m) := packed_lt _ _ _ (fun _ _ => patHi_lt h w)
  rw [and_mod_of_lt hmh, hmod]
  exact lword_and_mh w h m m hw hh _ _ fG fD (fun l h1 h2 => absurd h2 (by omega))
def onwR (h w m2 : ℕ) : ℕ := (1 <<< (m2 * (2*h*w))) / ((1 <<< (2*h*w)) - 1)
def csRaw (h w m2 m3 m4 m5 m6 m7 : ℕ) : Pilot.ChainH.CS :=
  ⟨onwR h w m2 * Pilot.ChainH.patHi h w,
   (onwR h w m2 * Pilot.ChainH.patHi h w) >>> ((m2 - m3) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patHi h w) >>> ((m2 - m4) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patHi h w) >>> ((m2 - m5) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patHi h w) >>> ((m2 - m6) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patHi h w) >>> ((m2 - m7) * (2*h*w)),
   onwR h w m2 * Pilot.ChainH.patBias h w,
   (onwR h w m2 * Pilot.ChainH.patBias h w) >>> ((m2 - m6) * (2*h*w)),
   onwR h w m2 * Pilot.ChainH.patCd h w,
   (onwR h w m2 * Pilot.ChainH.patCd h w) >>> ((m2 - m3) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patCd h w) >>> ((m2 - m4) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patCd h w) >>> ((m2 - m5) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patCd h w) >>> ((m2 - m6) * (2*h*w)),
   (onwR h w m2 * Pilot.ChainH.patCd h w) >>> ((m2 - m7) * (2*h*w)),
   1 <<< (m2 * (2*h*w)), 1 <<< (m4 * (2*h*w)), 1 <<< (m6 * (2*h*w)), 1 <<< (m7 * (2*h*w)),
   (1 <<< (m2 * (2*h*w))) - 1, (1 <<< (m4 * (2*h*w))) - 1, (1 <<< (m6 * (2*h*w))) - 1,
   (1 <<< (m7 * (2*h*w))) - 1,
   (1 <<< (m2 * (2*h*w))) - onwR h w m2 * Pilot.ChainH.patCd h w,
   (1 <<< (m4 * (2*h*w))) - (onwR h w m2 * Pilot.ChainH.patCd h w) >>> ((m2 - m4) * (2*h*w)),
   (1 <<< (m7 * (2*h*w))) - (onwR h w m2 * Pilot.ChainH.patCd h w) >>> ((m2 - m7) * (2*h*w))⟩
theorem cstS_spec {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 k = k (csRaw h w m2 m3 m4 m5 m6 m7) := by
  simp only [Pilot.ChainH.cstS, ChainUW.natStrict_eq]
  try rfl
structure CSR (h w : ℕ) (m : ChainG.Len) (cs : Pilot.ChainH.CS) : Prop where
  mh2 : cs.mh2 = ChainG.mhW h w m.m2
  mh3 : cs.mh3 = ChainG.mhW h w m.m3
  mh4 : cs.mh4 = ChainG.mhW h w m.m4
  mh5 : cs.mh5 = ChainG.mhW h w m.m5
  mh6 : cs.mh6 = ChainG.mhW h w m.m6
  mh7 : cs.mh7 = ChainG.mhW h w m.m7
  ms2 : cs.ms2 = msW h w m.m2
  ms6 : cs.ms6 = msW h w m.m6
  p22 : cs.p22 = pW h w m.m2
  lm2 : cs.lm2 = lmW h w m.m2
  lm4 : cs.lm4 = lmW h w m.m4
  lm6 : cs.lm6 = lmW h w m.m6
  lm7 : cs.lm7 = lmW h w m.m7
  k22 : cs.k22 = kW h w m.m2
  k24 : cs.k24 = kW h w m.m4
  k27 : cs.k27 = kW h w m.m7
theorem shl_pw (h w m : ℕ) : 1 <<< (m * (2*h*w)) = 2^(2*h*w*m) := by
  rw [Nat.one_shiftLeft, Nat.mul_comm m (2*h*w)]
theorem csRaw_ok (h w : ℕ) (hw : 0 < w) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (h3 : m.m3 ≤ m.m2) (h4 : m.m4 ≤ m.m2) (h5 : m.m5 ≤ m.m2) (h6 : m.m6 ≤ m.m2) (h7 : m.m7 ≤ m.m2) :
    CSR h w m (csRaw h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7) := by
  have e1 : onwR h w m.m2 = packed (2*h*w) m.m2 (fun _ => 1) := one_eq (2*h*w) m.m2 hlb
  have hp : Pilot.ChainH.patHi h w = patHi h w := rfl
  have hH : onwR h w m.m2 * Pilot.ChainH.patHi h w = packed (2*h*w) m.m2 (fun _ => patHi h w) := by
    rw [e1, one_mul_const, hp]
  have hB : onwR h w m.m2 * Pilot.ChainH.patBias h w = packed (2*h*w) m.m2 (fun _ => Pilot.ChainH.patBias h w) := by
    rw [e1, one_mul_const]
  have hC : onwR h w m.m2 * Pilot.ChainH.patCd h w = packed (2*h*w) m.m2 (fun _ => Pilot.ChainH.patCd h w) := by
    rw [e1, one_mul_const]
  have sH : ∀ mk, mk ≤ m.m2 → (onwR h w m.m2 * Pilot.ChainH.patHi h w) >>> ((m.m2 - mk) * (2*h*w)) =
      ChainG.mhW h w mk := by
    intro mk hk
    rw [hH]
    exact shr_const (2*h*w) m.m2 mk (patHi h w) (patHi_lt h w) hk
  have sC : ∀ mk, mk ≤ m.m2 → (onwR h w m.m2 * Pilot.ChainH.patCd h w) >>> ((m.m2 - mk) * (2*h*w)) =
      cdW h w mk := by
    intro mk hk
    rw [hC]
    exact shr_const (2*h*w) m.m2 mk (Pilot.ChainH.patCd h w) (patCd_lt h w hw) hk
  refine ⟨hH, sH _ h3, sH _ h4, sH _ h5, sH _ h6, sH _ h7, hB, ?_, shl_pw h w m.m2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (onwR h w m.m2 * Pilot.ChainH.patBias h w) >>> ((m.m2 - m.m6) * (2*h*w)) = msW h w m.m6
    rw [hB]
    exact shr_const (2*h*w) m.m2 m.m6 (Pilot.ChainH.patBias h w) (patBias_lt h w hw) h6
  · show (1 <<< (m.m2 * (2*h*w))) - 1 = lmW h w m.m2
    rw [shl_pw]
    rfl
  · show (1 <<< (m.m4 * (2*h*w))) - 1 = lmW h w m.m4
    rw [shl_pw]
    rfl
  · show (1 <<< (m.m6 * (2*h*w))) - 1 = lmW h w m.m6
    rw [shl_pw]
    rfl
  · show (1 <<< (m.m7 * (2*h*w))) - 1 = lmW h w m.m7
    rw [shl_pw]
    rfl
  · show (1 <<< (m.m2 * (2*h*w))) - onwR h w m.m2 * Pilot.ChainH.patCd h w = kW h w m.m2
    rw [hC, shl_pw]
    rfl
  · show (1 <<< (m.m4 * (2*h*w))) - (onwR h w m.m2 * Pilot.ChainH.patCd h w) >>> ((m.m2 - m.m4) * (2*h*w)) =
      kW h w m.m4
    rw [sC _ h4, shl_pw]
    rfl
  · show (1 <<< (m.m7 * (2*h*w))) - (onwR h w m.m2 * Pilot.ChainH.patCd h w) >>> ((m.m2 - m.m7) * (2*h*w)) =
      kW h w m.m7
    rw [sC _ h7, shl_pw]
    rfl
structure SIn where
  n0 : ℕ
  nw : ℕ
  nr : ℕ
  na : ℕ
  nm : ℕ
  p0 : ℕ → ℕ → ℤ
  wv : ℕ → ℕ → ℤ
  r1 : ℕ → ℕ → ℤ
  av : ℕ → ℕ → ℤ
  am : ℕ → ℕ → ℤ
def sg (neg : Bool) (x y : ℤ) : ℤ := bif neg then y - x else x + y
def ua (h : ℕ) (I : SIn) : ℕ → ℕ → ℤ := ucv h I.n0 I.nw I.p0 I.wv
def ub (h : ℕ) (I : SIn) : ℕ → ℕ → ℤ := ucv h I.nr (1 + I.nr) I.r1 (lsh I.r1)
def q2 (h : ℕ) (neg : Bool) (I : SIn) : ℕ → ℕ → ℤ :=
  fun l s => sg neg (fgar h (ua h I) l s) (fgar h (ub h I) l s)
def r2 (h : ℕ) (neg : Bool) (I : SIn) : ℕ → ℕ → ℤ :=
  fun l s => sg neg (fdat h (ua h I) l s) (fdat h (ub h I) l s)
def u3 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := ucv h m.m2 I.nm (r2 h neg I) I.am
def r3 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdat h (u3 h neg I m)
def u4 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := ucv h m.m4 m.m4 (r2 h neg I) (r2 h neg I)
def r4 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdat h (u4 h neg I m)
def u5 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  ucv h m.m4 (1 + I.na) (r4 h neg I m) (lsh I.av)
def r5 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdat h (u5 h neg I m)
def u6 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := ucv h m.m6 m.m6 (r4 h neg I m) (r2 h neg I)
def r6 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdat h (u6 h neg I m)
def u7 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := ucv h m.m7 m.m7 (r5 h neg I m) (r2 h neg I)
def r7 (h : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : ℕ → ℕ → ℤ := fdat h (u7 h neg I m)
structure SOK (h w : ℕ) (neg : Bool) (I : SIn) (m : ChainG.Len) : Prop where
  s2 : SB h w m.m2 (q2 h neg I) (r2 h neg I)
  s3 : SB h w m.m3 (fgar h (u3 h neg I m)) (r3 h neg I m)
  s4 : SB h w m.m4 (fgar h (u4 h neg I m)) (r4 h neg I m)
  s5 : SB h w m.m5 (fgar h (u5 h neg I m)) (r5 h neg I m)
  s6 : SB h w m.m6 (fgar h (u6 h neg I m)) (r6 h neg I m)
  s7 : SB h w m.m7 (fgar h (u7 h neg I m)) (r7 h neg I m)
theorem lev2 {h w m zp zq : ℕ} (neg : Bool) {Ga Da Gb Db : ℕ → ℕ → ℤ}
    (tp : TR h w m zp (lword ((2:ℤ)^w) h m Ga Da)) (tq : TR h w m zq (lword ((2:ℤ)^w) h m Gb Db)) :
    TR h w m (bif neg then (zq + pW h w m) - (zp &&& lmW h w m) else zp + zq)
      (lword ((2:ℤ)^w) h m (fun l s => sg neg (Ga l s) (Gb l s)) (fun l s => sg neg (Da l s) (Db l s))) := by
  cases neg
  · show TR h w m (zp + zq) _
    have e : lword ((2:ℤ)^w) h m (fun l s => sg false (Ga l s) (Gb l s)) (fun l s => sg false (Da l s) (Db l s)) =
        lword ((2:ℤ)^w) h m Ga Da + lword ((2:ℤ)^w) h m Gb Db := by
      rw [lword_add]
      apply lword_congr <;> intro l _ s _ <;> simp [sg]
    rw [e]
    exact tr_add tp tq
  · show TR h w m ((zq + pW h w m) - (zp &&& lmW h w m)) _
    have e1 : lword ((2:ℤ)^w) h m (fun l s => sg true (Ga l s) (Gb l s)) (fun l s => sg true (Da l s) (Db l s)) +
        lword ((2:ℤ)^w) h m Ga Da = lword ((2:ℤ)^w) h m Gb Db := by
      rw [lword_add]
      apply lword_congr <;> intro l _ s _ <;> simp [sg]
    have e : lword ((2:ℤ)^w) h m (fun l s => sg true (Ga l s) (Gb l s)) (fun l s => sg true (Da l s) (Db l s)) =
        lword ((2:ℤ)^w) h m Gb Db - lword ((2:ℤ)^w) h m Ga Da := by
      linarith [e1]
    rw [e]
    exact tr_subp tq tp
set_option maxHeartbeats 1000000 in
theorem chainR_spec {α : Type} (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (cs : Pilot.ChainH.CS) (m : ChainG.Len)
    (hc : CSR h w m cs) (neg : Bool) (I : SIn) (P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5)
    (hP0 : TR h w m.m2 P0 (enc ((2:ℤ)^w) h I.n0 I.p0))
    (hWc : TR h w m.m2 Wc (enc ((2:ℤ)^w) h I.nw I.wv * (((2:ℤ)^w)^h + 1)))
    (hR1 : TR h w m.m2 R1 (enc ((2:ℤ)^w) h I.nr I.r1))
    (hR1cT : TR h w m.m2 R1cT (enc ((2:ℤ)^w) h (1 + I.nr) (lsh I.r1) * (((2:ℤ)^w)^h + 1)))
    (hAcT : TR h w m.m4 AcT (enc ((2:ℤ)^w) h (1 + I.na) (lsh I.av) * (((2:ℤ)^w)^h + 1)))
    (hAmc : TR h w m.m2 Amc (enc ((2:ℤ)^w) h I.nm I.am * (((2:ℤ)^w)^h + 1)))
    (S : SOK h w neg I m) :
    Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc k =
      k [enc (2^w) h m.m2 (bz w (r2 h neg I)), enc (2^w) h m.m3 (bz w (r3 h neg I m)),
         enc (2^w) h m.m4 (bz w (r4 h neg I m)), enc (2^w) h m.m5 (bz w (r5 h neg I m)),
         enc (2^w) h m.m6 (bz w (r6 h neg I m)), enc (2^w) h m.m7 (bz w (r7 h neg I m))] := by
  have tp := tr_congr (tr_mul hP0 hWc) (prod_lanes h w m.m2 I.n0 I.nw I.p0 I.wv)
  have tq := tr_congr (tr_mul hR1 hR1cT) (prod_lanes h w m.m2 I.nr (1 + I.nr) I.r1 (lsh I.r1))
  have F2 : ((bif neg then (R1 * R1cT + cs.p22) - (P0 * Wc &&& cs.lm2) else P0 * Wc + R1 * R1cT) + cs.ms2) &&&
      cs.mh2 = enc (2^w) h m.m2 (bz w (r2 h neg I)) := by
    rw [hc.p22, hc.lm2, hc.ms2, hc.mh2]
    exact fold_signed hw hh (lev2 neg tp tq) S.s2 (msW_mod hw (le_refl _))
  have tv2 : TR h w m.m2 (enc (2^w) h m.m2 (bz w (r2 h neg I)) + kW h w m.m2)
      (enc ((2:ℤ)^w) h m.m2 (r2 h neg I)) := bias_twos hw rfl (sb_low S.s2)
  have F3 : ((enc (2^w) h m.m2 (bz w (r2 h neg I)) + cs.k22) * Amc + cs.ms2) &&& cs.mh3 =
      enc (2^w) h m.m3 (bz w (r3 h neg I m)) := by
    rw [hc.k22, hc.ms2, hc.mh3]
    have t3 := tr_congr (tr_mul (tr_mono o3 tv2) (tr_mono o3 hAmc))
      (prod_lanes h w m.m3 m.m2 I.nm (r2 h neg I) I.am)
    exact fold_signed hw hh t3 S.s3 (msW_mod hw o3)
  have tv24 : TR h w m.m4 ((enc (2^w) h m.m2 (bz w (r2 h neg I)) + kW h w m.m2) &&& lmW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (r2 h neg I)) := tr_congr (tr_low o4 tv2) (enc_trunc h w o4 _)
  have F4 : (((enc (2^w) h m.m2 (bz w (r2 h neg I)) + cs.k22) &&& cs.lm4) *
      (((enc (2^w) h m.m2 (bz w (r2 h neg I)) + cs.k22) &&& cs.lm4) * Pilot.ChainH.cm h w) + cs.ms2) &&& cs.mh4 =
      enc (2^w) h m.m4 (bz w (r4 h neg I m)) := by
    rw [hc.k22, hc.lm4, hc.ms2, hc.mh4]
    have t4 := tr_congr (tr_mul tv24 (tr_mul tv24 (tr_cm h w m.m4)))
      (prod_lanes h w m.m4 m.m4 m.m4 (r2 h neg I) (r2 h neg I))
    exact fold_signed hw hh t4 S.s4 (msW_mod hw o4)
  have tv4 : TR h w m.m4 (enc (2^w) h m.m4 (bz w (r4 h neg I m)) + kW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (r4 h neg I m)) := bias_twos hw rfl (sb_low S.s4)
  have F5 : ((enc (2^w) h m.m4 (bz w (r4 h neg I m)) + cs.k24) * AcT + cs.ms2) &&& cs.mh5 =
      enc (2^w) h m.m5 (bz w (r5 h neg I m)) := by
    rw [hc.k24, hc.ms2, hc.mh5]
    have t5 := tr_congr (tr_mul (tr_mono o5 tv4) (tr_mono o5 hAcT))
      (prod_lanes h w m.m5 m.m4 (1 + I.na) (r4 h neg I m) (lsh I.av))
    exact fold_signed hw hh t5 S.s5 (msW_mod hw (o5.trans o4))
  have tv26 : TR h w m.m6 (((enc (2^w) h m.m2 (bz w (r2 h neg I)) + kW h w m.m2) &&& lmW h w m.m4) &&&
      lmW h w m.m6) (enc ((2:ℤ)^w) h m.m6 (r2 h neg I)) := tr_congr (tr_low o6 tv24) (enc_trunc h w o6 _)
  have tv46 : TR h w m.m6 ((enc (2^w) h m.m4 (bz w (r4 h neg I m)) + kW h w m.m4) &&& lmW h w m.m6)
      (enc ((2:ℤ)^w) h m.m6 (r4 h neg I m)) := tr_congr (tr_low o6 tv4) (enc_trunc h w o6 _)
  have F6 : (((enc (2^w) h m.m4 (bz w (r4 h neg I m)) + cs.k24) &&& cs.lm6) *
      ((((enc (2^w) h m.m2 (bz w (r2 h neg I)) + cs.k22) &&& cs.lm4) &&& cs.lm6) * Pilot.ChainH.cm h w) +
      cs.ms6) &&& cs.mh6 = enc (2^w) h m.m6 (bz w (r6 h neg I m)) := by
    rw [hc.k24, hc.lm6, hc.k22, hc.lm4, hc.ms6, hc.mh6]
    have t6 := tr_congr (tr_mul tv46 (tr_mul tv26 (tr_cm h w m.m6)))
      (prod_lanes h w m.m6 m.m6 m.m6 (r4 h neg I m) (r2 h neg I))
    exact fold_signed hw hh t6 S.s6 (msW_mod hw (le_refl _))
  have hb5 : ∀ l < m.m7, ∀ s < h, bz w (r5 h neg I m) l s < 2^w :=
    fun l hl s hs => bz_lt hw (S.s5 l (by omega) s hs).2.1 (S.s5 l (by omega) s hs).2.2
  have f57 : enc (2^w) h m.m5 (bz w (r5 h neg I m)) &&& ChainG.mhW h w m.m7 =
      enc (2^w) h m.m7 (bz w (r5 h neg I m)) :=
    enc_and_mh w h m.m5 m.m7 hw hh _ hb5 (fun l h1 h2 => absurd h2 (by omega))
  have tv5 : TR h w m.m7 (enc (2^w) h m.m7 (bz w (r5 h neg I m)) + kW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 (r5 h neg I m)) :=
    bias_twos hw rfl (fun l hl s hs => (S.s5 l (by omega) s hs).2.1)
  have tv27 : TR h w m.m7 ((((enc (2^w) h m.m2 (bz w (r2 h neg I)) + kW h w m.m2) &&& lmW h w m.m4) &&&
      lmW h w m.m6) &&& lmW h w m.m7) (enc ((2:ℤ)^w) h m.m7 (r2 h neg I)) :=
    tr_congr (tr_low o7 tv26) (enc_trunc h w o7 _)
  have F7 : (((enc (2^w) h m.m5 (bz w (r5 h neg I m)) &&& cs.mh7) + cs.k27) *
      (((((enc (2^w) h m.m2 (bz w (r2 h neg I)) + cs.k22) &&& cs.lm4) &&& cs.lm6) &&& cs.lm7) *
        Pilot.ChainH.cm h w) + cs.ms6) &&& cs.mh7 = enc (2^w) h m.m7 (bz w (r7 h neg I m)) := by
    rw [hc.mh7, hc.k27, hc.k22, hc.lm4, hc.lm6, hc.lm7, hc.ms6, f57]
    have t7 := tr_congr (tr_mul tv5 (tr_mul tv27 (tr_cm h w m.m7)))
      (prod_lanes h w m.m7 m.m7 m.m7 (r5 h neg I m) (r2 h neg I))
    exact fold_signed hw hh t7 S.s7 (msW_mod hw o7)
  simp only [Pilot.ChainH.chainR, ChainUW.natStrict_eq]
  rw [F2, F3, F4, F5, F6, F7]
theorem chainR_cst {α : Type} (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (neg : Bool) (I : SIn) (P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5)
    (hP0 : TR h w m.m2 P0 (enc ((2:ℤ)^w) h I.n0 I.p0))
    (hWc : TR h w m.m2 Wc (enc ((2:ℤ)^w) h I.nw I.wv * (((2:ℤ)^w)^h + 1)))
    (hR1 : TR h w m.m2 R1 (enc ((2:ℤ)^w) h I.nr I.r1))
    (hR1cT : TR h w m.m2 R1cT (enc ((2:ℤ)^w) h (1 + I.nr) (lsh I.r1) * (((2:ℤ)^w)^h + 1)))
    (hAcT : TR h w m.m4 AcT (enc ((2:ℤ)^w) h (1 + I.na) (lsh I.av) * (((2:ℤ)^w)^h + 1)))
    (hAmc : TR h w m.m2 Amc (enc ((2:ℤ)^w) h I.nm I.am * (((2:ℤ)^w)^h + 1)))
    (S : SOK h w neg I m) :
    Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc k) =
      k [enc (2^w) h m.m2 (bz w (r2 h neg I)), enc (2^w) h m.m3 (bz w (r3 h neg I m)),
         enc (2^w) h m.m4 (bz w (r4 h neg I m)), enc (2^w) h m.m5 (bz w (r5 h neg I m)),
         enc (2^w) h m.m6 (bz w (r6 h neg I m)), enc (2^w) h m.m7 (bz w (r7 h neg I m))] := by
  rw [cstS_spec]
  exact chainR_spec h w hw hh _ m (csRaw_ok h w hw hlb m o3 o4 (by omega) (by omega) (by omega)) neg I
    P0 Wc R1 R1cT AcT Amc k o3 o4 o5 o6 o7 o75 hP0 hWc hR1 hR1cT hAcT hAmc S
end CutSound.ChainR
end
section
namespace CutSound.ChainC
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
def sgv (b : Bool) (x : ℤ) : ℤ := bif b then x else -x
theorem sgv_true (x : ℤ) : sgv true x = x := rfl
theorem sgv_false (x : ℤ) : sgv false x = -x := rfl
theorem sgv_not (b : Bool) (x : ℤ) : sgv (!b) x = -(sgv b x) := by
  cases b <;> simp [sgv]
def posL (ts : List (Bool × ℕ)) : List ℕ := (ts.filter (fun t => t.1)).map (fun t => t.2)
def negL (ts : List (Bool × ℕ)) : List ℕ := (ts.filter (fun t => !t.1)).map (fun t => t.2)
theorem foldl_add (x : ℕ) (xs : List ℕ) : xs.foldl (· + ·) x = x + xs.sum := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    try omega
theorem lsum_eq (L : List ℕ) : Pilot.ChainH.lsum L = L.sum := by
  cases L with
  | nil => first | rfl | simp [Pilot.ChainH.lsum]
  | cons x xs =>
    show xs.foldl (· + ·) x = (x :: xs).sum
    rw [foldl_add, List.sum_cons]
theorem psub_eq (P N : List ℕ) : Pilot.ChainH.psub P N = P.sum - N.sum := by
  cases N with
  | nil =>
    show Pilot.ChainH.lsum P = P.sum - ([] : List ℕ).sum
    rw [lsum_eq]
    simp
  | cons y ys =>
    show Pilot.ChainH.lsum P - Pilot.ChainH.lsum (y :: ys) = P.sum - (y :: ys).sum
    rw [lsum_eq, lsum_eq]
theorem kmul_eq (x k : ℕ) : Pilot.ChainH.kmul x k = x * k := by
  unfold Pilot.ChainH.kmul
  by_cases hk : k = 1
  · rw [if_pos hk, hk, Nat.mul_one]
  · rw [if_neg hk]
theorem comb_lists (c : ℤ) (ts : List (Bool × ℕ)) :
    (ts.map (fun t => sgv t.1 ((t.2 : ℤ) - c))).sum =
      ((posL ts).sum : ℤ) - ((negL ts).sum : ℤ) - c * (((posL ts).length : ℤ) - ((negL ts).length : ℤ)) := by
  induction ts with
  | nil => simp [posL, negL]
  | cons t ts ih =>
    obtain ⟨b, x⟩ := t
    cases b
    · have hp : posL ((false, x) :: ts) = posL ts := rfl
      have hn : negL ((false, x) :: ts) = x :: negL ts := rfl
      rw [hp, hn]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      simp only [sgv_false]
      push_cast
      ring
    · have hp : posL ((true, x) :: ts) = x :: posL ts := rfl
      have hn : negL ((true, x) :: ts) = negL ts := rfl
      rw [hp, hn]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      simp only [sgv_true]
      push_cast
      ring
theorem nat_sub_cast {A B : ℕ} {v : ℤ} (hA : (A : ℤ) - (B : ℤ) = v) (h0 : 0 ≤ v) :
    ((A - B : ℕ) : ℤ) = v := by
  have hle : B ≤ A := by omega
  rw [Nat.cast_sub hle]
  exact hA
theorem corr_sum (cd n k : ℕ) :
    ((((if n < k then [Pilot.ChainH.kmul cd (k - n)] else []) : List ℕ).sum : ℕ) : ℤ) -
      ((((if k < n then [Pilot.ChainH.kmul cd (n - k)] else []) : List ℕ).sum : ℕ) : ℤ) =
      (cd : ℤ) * ((k : ℤ) - (n : ℤ)) := by
  rcases lt_trichotomy n k with hl | he | hg
  · rw [if_pos hl, if_neg (show ¬ (k < n) by omega)]
    simp only [List.sum_cons, List.sum_nil, kmul_eq, Nat.add_zero]
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hl)]
    first
    | ring
    | (push_cast; ring)
  · subst he
    simp
  · rw [if_neg (show ¬ (n < k) by omega), if_pos hg]
    simp only [List.sum_cons, List.sum_nil, kmul_eq, Nat.add_zero]
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hg)]
    first
    | ring
    | (push_cast; ring)
theorem psub_corr (P N X : List ℕ) (x cd k : ℕ) (v : ℤ) (hX : X.sum = x)
    (hv : v = (P.sum : ℤ) + (x : ℤ) - (N.sum : ℤ) + (cd : ℤ) * ((k : ℤ) - (P.length : ℤ))) (h0 : 0 ≤ v) :
    ((Pilot.ChainH.psub (P ++ X ++ (if P.length < k then [Pilot.ChainH.kmul cd (k - P.length)] else []))
      (N ++ (if k < P.length then [Pilot.ChainH.kmul cd (P.length - k)] else [])) : ℕ) : ℤ) = v := by
  have hc := corr_sum cd P.length k
  rw [psub_eq]
  refine nat_sub_cast ?_ h0
  rw [hv]
  simp only [List.sum_append, hX, Nat.cast_add]
  linear_combination hc
theorem comb_cast (cd p2 : ℕ) (vout : Bool) (ts : List (Bool × ℕ))
    (h0 : 0 ≤ (ts.map (fun t => sgv t.1 ((t.2 : ℤ) - (cd : ℤ)))).sum + (bif vout then (p2 : ℤ) else (cd : ℤ))) :
    ((Pilot.ChainH.comb cd p2 vout ts : ℕ) : ℤ) =
      (ts.map (fun t => sgv t.1 ((t.2 : ℤ) - (cd : ℤ)))).sum + (bif vout then (p2 : ℤ) else (cd : ℤ)) := by
  have key := comb_lists (cd : ℤ) ts
  cases vout
  · exact psub_corr (posL ts) (negL ts) [] 0 cd (1 + (negL ts).length) _ rfl
      (by rw [key, cond_false]; push_cast; ring) h0
  · exact psub_corr (posL ts) (negL ts) [p2] p2 cd (0 + (negL ts).length) _ (by simp)
      (by rw [key, cond_true]; push_cast; ring) h0
theorem bz_sub {h w m : ℕ} (hw : 0 < w) {D : ℕ → ℕ → ℤ} (hD : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D l s) :
    ((enc (2^w) h m (bz w D) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ) = enc ((2:ℤ)^w) h m D := by
  rw [enc_bz_cast hD, cdW_cast h w m hw]
  ring
def DR (h w m : ℕ) (E : ℕ → ℕ → ℤ) : Prop :=
  ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ E l s ∧ E l s < 2^(w-1)
theorem enc_lower {h w m : ℕ} (hw : 0 < w) {E : ℕ → ℕ → ℤ} (hE : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ E l s) :
    0 ≤ enc ((2:ℤ)^w) h m E + (2:ℤ)^(2*h*w*m) := by
  have k1 : ((enc (2^w) h m (bz w E) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ) = enc ((2:ℤ)^w) h m E := bz_sub hw hE
  have k3 : cdW h w m ≤ 2^(2*h*w*m) := by
    unfold cdW
    exact le_of_lt (packed_lt _ _ _ (fun _ _ => patCd_lt h w hw))
  have k4 : ((cdW h w m : ℕ) : ℤ) ≤ (2:ℤ)^(2*h*w*m) := by exact_mod_cast k3
  have k5 : (0:ℤ) ≤ ((enc (2^w) h m (bz w E) : ℕ) : ℤ) := by positivity
  linarith
theorem comb_bias {h w m : ℕ} (p2 : ℕ) (hw : 0 < w) (ts : List (Bool × ℕ)) {E : ℕ → ℕ → ℤ}
    (hsum : (ts.map (fun t => sgv t.1 ((t.2 : ℤ) - ((cdW h w m : ℕ) : ℤ)))).sum = enc ((2:ℤ)^w) h m E)
    (hE : DR h w m E) :
    Pilot.ChainH.comb (cdW h w m) p2 false ts = enc (2^w) h m (bz w E) := by
  have k1 : ((enc (2^w) h m (bz w E) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ) = enc ((2:ℤ)^w) h m E :=
    bz_sub hw (fun l hl s hs => (hE l hl s hs).1)
  have k5 : (0:ℤ) ≤ ((enc (2^w) h m (bz w E) : ℕ) : ℤ) := by positivity
  have hc := comb_cast (cdW h w m) p2 false ts (by rw [hsum, cond_false]; linarith)
  rw [hsum, cond_false] at hc
  have e : ((Pilot.ChainH.comb (cdW h w m) p2 false ts : ℕ) : ℤ) = ((enc (2^w) h m (bz w E) : ℕ) : ℤ) := by
    rw [hc]
    linarith
  exact_mod_cast e
theorem comb_twos {h w m cd p2 : ℕ} (hw : 0 < w) (hp : p2 = pW h w m) (ts : List (Bool × ℕ))
    {E : ℕ → ℕ → ℤ}
    (hsum : (ts.map (fun t => sgv t.1 ((t.2 : ℤ) - (cd : ℤ)))).sum = enc ((2:ℤ)^w) h m E)
    (hE : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ E l s) :
    ((Pilot.ChainH.comb cd p2 true ts : ℕ) : ℤ) = enc ((2:ℤ)^w) h m E + (2:ℤ)^(2*h*w*m) := by
  have hp' : ((p2 : ℕ) : ℤ) = (2:ℤ)^(2*h*w*m) := by
    rw [hp]
    unfold pW
    first
    | (push_cast; ring)
    | push_cast
    | norm_num
  have low := enc_lower hw hE
  have hc := comb_cast cd p2 true ts (by rw [hsum, cond_true, hp']; exact low)
  rw [hc, hsum, cond_true, hp']
theorem tr_of_cast {h w m V : ℕ} {X : ℤ} (hV : ((V : ℕ) : ℤ) = X + (2:ℤ)^(2*h*w*m)) : TR h w m V X := by
  unfold TR
  rw [hV]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-1, by ring⟩
theorem tr_eq {h w m V : ℕ} {X Y : ℤ} (hv : TR h w m V X) (e : X = Y) : TR h w m V Y := by
  rw [← e]
  exact hv
theorem enc_ext (B : ℤ) (h n : ℕ) {a b : ℕ → ℕ → ℤ} (e : ∀ l s, a l s = b l s) :
    enc B h n a = enc B h n b := by
  have hab : a = b := funext (fun l => funext (fun s => e l s))
  rw [hab]
theorem enc_add (B : ℤ) (h n : ℕ) (a b : ℕ → ℕ → ℤ) :
    enc B h n a + enc B h n b = enc B h n (fun l s => a l s + b l s) := by
  unfold enc
  rw [← gword_add]
  apply gword_congr
  intro l _
  show B^h * gword B h (a l) + B^h * gword B h (b l) = B^h * gword B h (fun s => a l s + b l s)
  rw [gword_add B h (a l) (b l)]
  ring
theorem enc_smul (B c : ℤ) (h n : ℕ) (a : ℕ → ℕ → ℤ) :
    c * enc B h n a = enc B h n (fun l s => c * a l s) := by
  unfold enc
  rw [gword_smul]
  apply gword_congr
  intro l _
  show c * (B^h * gword B h (a l)) = B^h * gword B h (fun s => c * a l s)
  rw [← gword_smul B c h (a l)]
  ring
theorem enc_sub (B : ℤ) (h n : ℕ) (a b : ℕ → ℕ → ℤ) :
    enc B h n a - enc B h n b = enc B h n (fun l s => a l s - b l s) := by
  have e1 : (-1) * enc B h n b = enc B h n (fun l s => (-1) * b l s) := enc_smul B (-1) h n b
  have e2 : enc B h n a + enc B h n (fun l s => (-1) * b l s) =
      enc B h n (fun l s => a l s + (-1) * b l s) := enc_add B h n a _
  have e3 : enc B h n (fun l s => a l s + (-1) * b l s) = enc B h n (fun l s => a l s - b l s) :=
    enc_ext B h n (fun l s => by ring)
  rw [← e3, ← e2, ← e1]
  ring
theorem enc_sgv (B : ℤ) (h n : ℕ) (b : Bool) (a : ℕ → ℕ → ℤ) :
    sgv b (enc B h n a) = enc B h n (fun l s => sgv b (a l s)) := by
  cases b
  · have e1 : (-1) * enc B h n a = enc B h n (fun l s => (-1) * a l s) := enc_smul B (-1) h n a
    have e2 : enc B h n (fun l s => (-1) * a l s) = enc B h n (fun l s => sgv false (a l s)) :=
      enc_ext B h n (fun l s => by rw [sgv_false]; ring)
    rw [← e2, ← e1, sgv_false]
    ring
  · first
    | rfl
    | exact enc_ext B h n (fun l s => rfl)
theorem comb2_bias {h w m F1 F2 : ℕ} (hw : 0 < w) (b1 b2 : Bool) {D1 D2 : ℕ → ℕ → ℤ}
    (h1 : F1 = enc (2^w) h m (bz w D1)) (h2 : F2 = enc (2^w) h m (bz w D2))
    (l1 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D1 l s) (l2 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D2 l s)
    (E : ℕ → ℕ → ℤ) (eE : ∀ l s, E l s = sgv b1 (D1 l s) - sgv b2 (D2 l s)) (hE : DR h w m E) :
    Pilot.ChainH.comb (cdW h w m) 0 false [(b1, F1), (!b2, F2)] = enc (2^w) h m (bz w E) := by
  refine comb_bias 0 hw _ ?_ hE
  subst h1 h2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  show sgv b1 (((enc (2^w) h m (bz w D1) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      sgv (!b2) (((enc (2^w) h m (bz w D2) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) = _
  rw [bz_sub hw l1, bz_sub hw l2, sgv_not, enc_sgv, enc_sgv]
  have e1 : enc ((2:ℤ)^w) h m E = enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) :=
    enc_ext _ _ _ eE
  have e2 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s)) - enc ((2:ℤ)^w) h m (fun l s => sgv b2 (D2 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) := enc_sub _ _ _ _ _
  rw [e1, ← e2]
  ring
theorem comb3n_bias {h w m F1 F2 F3 : ℕ} (hw : 0 < w) (b1 b2 b3 : Bool) {D1 D2 D3 : ℕ → ℕ → ℤ}
    (h1 : F1 = enc (2^w) h m (bz w D1)) (h2 : F2 = enc (2^w) h m (bz w D2))
    (h3 : F3 = enc (2^w) h m (bz w D3))
    (l1 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D1 l s) (l2 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D2 l s)
    (l3 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D3 l s)
    (E : ℕ → ℕ → ℤ) (eE : ∀ l s, E l s = sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s))
    (hE : DR h w m E) :
    Pilot.ChainH.comb (cdW h w m) 0 false [(b1, F1), (!b2, F2), (!b3, F3)] = enc (2^w) h m (bz w E) := by
  refine comb_bias 0 hw _ ?_ hE
  subst h1 h2 h3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  show sgv b1 (((enc (2^w) h m (bz w D1) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      (sgv (!b2) (((enc (2^w) h m (bz w D2) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      sgv (!b3) (((enc (2^w) h m (bz w D3) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ))) = _
  rw [bz_sub hw l1, bz_sub hw l2, bz_sub hw l3, sgv_not, sgv_not, enc_sgv, enc_sgv, enc_sgv]
  have e1 : enc ((2:ℤ)^w) h m E =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s)) :=
    enc_ext _ _ _ eE
  have e2 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s)) - enc ((2:ℤ)^w) h m (fun l s => sgv b2 (D2 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) := enc_sub _ _ _ _ _
  have e3 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) -
      enc ((2:ℤ)^w) h m (fun l s => sgv b3 (D3 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s)) :=
    enc_sub _ _ _ _ _
  rw [e1, ← e3, ← e2]
  ring
theorem comb3_twos {h w m p2 F1 F2 F3 : ℕ} (hw : 0 < w) (hp : p2 = pW h w m) (b1 b2 b3 : Bool)
    {D1 D2 D3 : ℕ → ℕ → ℤ}
    (h1 : F1 = enc (2^w) h m (bz w D1)) (h2 : F2 = enc (2^w) h m (bz w D2))
    (h3 : F3 = enc (2^w) h m (bz w D3))
    (l1 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D1 l s) (l2 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D2 l s)
    (l3 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D3 l s)
    (E : ℕ → ℕ → ℤ) (eE : ∀ l s, E l s = sgv b1 (D1 l s) - sgv b2 (D2 l s) + sgv b3 (D3 l s))
    (hE : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ E l s) :
    ((Pilot.ChainH.comb (cdW h w m) p2 true [(b1, F1), (!b2, F2), (b3, F3)] : ℕ) : ℤ) =
      enc ((2:ℤ)^w) h m E + (2:ℤ)^(2*h*w*m) := by
  refine comb_twos hw hp _ ?_ hE
  subst h1 h2 h3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  show sgv b1 (((enc (2^w) h m (bz w D1) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      (sgv (!b2) (((enc (2^w) h m (bz w D2) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      sgv b3 (((enc (2^w) h m (bz w D3) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ))) = _
  rw [bz_sub hw l1, bz_sub hw l2, bz_sub hw l3, sgv_not, enc_sgv, enc_sgv, enc_sgv]
  have e1 : enc ((2:ℤ)^w) h m E =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) + sgv b3 (D3 l s)) :=
    enc_ext _ _ _ eE
  have e2 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s)) - enc ((2:ℤ)^w) h m (fun l s => sgv b2 (D2 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) := enc_sub _ _ _ _ _
  have e3 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) +
      enc ((2:ℤ)^w) h m (fun l s => sgv b3 (D3 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) + sgv b3 (D3 l s)) :=
    enc_add _ _ _ _ _
  rw [e1, ← e3, ← e2]
  ring
theorem comb4_twos {h w m p2 F1 F2 F3 F4 : ℕ} (hw : 0 < w) (hp : p2 = pW h w m) (b1 b2 b3 b4 : Bool)
    {D1 D2 D3 D4 : ℕ → ℕ → ℤ}
    (h1 : F1 = enc (2^w) h m (bz w D1)) (h2 : F2 = enc (2^w) h m (bz w D2))
    (h3 : F3 = enc (2^w) h m (bz w D3)) (h4 : F4 = enc (2^w) h m (bz w D4))
    (l1 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D1 l s) (l2 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D2 l s)
    (l3 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D3 l s) (l4 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ D4 l s)
    (E : ℕ → ℕ → ℤ)
    (eE : ∀ l s, E l s = sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s) + sgv b4 (D4 l s))
    (hE : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ E l s) :
    ((Pilot.ChainH.comb (cdW h w m) p2 true [(b1, F1), (!b2, F2), (!b3, F3), (b4, F4)] : ℕ) : ℤ) =
      enc ((2:ℤ)^w) h m E + (2:ℤ)^(2*h*w*m) := by
  refine comb_twos hw hp _ ?_ hE
  subst h1 h2 h3 h4
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  show sgv b1 (((enc (2^w) h m (bz w D1) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      (sgv (!b2) (((enc (2^w) h m (bz w D2) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      (sgv (!b3) (((enc (2^w) h m (bz w D3) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)) +
      sgv b4 (((enc (2^w) h m (bz w D4) : ℕ) : ℤ) - ((cdW h w m : ℕ) : ℤ)))) = _
  rw [bz_sub hw l1, bz_sub hw l2, bz_sub hw l3, bz_sub hw l4, sgv_not, sgv_not,
    enc_sgv, enc_sgv, enc_sgv, enc_sgv]
  have e1 : enc ((2:ℤ)^w) h m E =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s) + sgv b4 (D4 l s)) :=
    enc_ext _ _ _ eE
  have e2 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s)) - enc ((2:ℤ)^w) h m (fun l s => sgv b2 (D2 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) := enc_sub _ _ _ _ _
  have e3 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s)) -
      enc ((2:ℤ)^w) h m (fun l s => sgv b3 (D3 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s)) :=
    enc_sub _ _ _ _ _
  have e4 : enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s)) +
      enc ((2:ℤ)^w) h m (fun l s => sgv b4 (D4 l s)) =
      enc ((2:ℤ)^w) h m (fun l s => sgv b1 (D1 l s) - sgv b2 (D2 l s) - sgv b3 (D3 l s) + sgv b4 (D4 l s)) :=
    enc_add _ _ _ _ _
  rw [e1, ← e4, ← e3, ← e2]
  ring
def fpd (h La Lb : ℕ) (a b : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fdat h (ucv h La Lb a b)
def fpg (h La Lb : ℕ) (a b : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fgar h (ucv h La Lb a b)
def zadd (a b : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun l s => a l s + b l s
def zsub (a b : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun l s => a l s - b l s
def zdbl (a : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun l s => 2 * a l s
def kRe (h La Lb : ℕ) (s1 s2 : Bool) (X0 X1 Y0 Y1 : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  fun l s => sgv s1 (fpd h La Lb X0 Y0 l s) - sgv s2 (fpd h La Lb X1 Y1 l s)
def kIm (h La Lb : ℕ) (s1 s2 s3 : Bool) (X0 X1 X2 Y0 Y1 Y2 : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  fun l s => sgv s3 (fpd h La Lb X2 Y2 l s) - sgv s1 (fpd h La Lb X0 Y0 l s) - sgv s2 (fpd h La Lb X1 Y1 l s)
structure KS (h w m La Lb : ℕ) (X0 X1 X2 Y0 Y1 Y2 : ℕ → ℕ → ℤ) : Prop where
  s0 : SB h w m (fpg h La Lb X0 Y0) (fpd h La Lb X0 Y0)
  s1 : SB h w m (fpg h La Lb X1 Y1) (fpd h La Lb X1 Y1)
  s2 : SB h w m (fpg h La Lb X2 Y2) (fpd h La Lb X2 Y2)
theorem kara_spec {α : Type} {h w m La Lb ms x0 x1 x2 y0 y1 y2 : ℕ} (hw : 0 < w) (hh : 0 < h)
    (s1 s2 s3 : Bool) {X0 X1 X2 Y0 Y1 Y2 : ℕ → ℕ → ℤ} (R J : ℕ → ℕ → ℤ)
    (hms : Nat.mod ms (2^(2*h*w*m)) = msW h w m)
    (hx0 : TR h w m x0 (enc ((2:ℤ)^w) h La X0)) (hx1 : TR h w m x1 (enc ((2:ℤ)^w) h La X1))
    (hx2 : TR h w m x2 (enc ((2:ℤ)^w) h La X2))
    (hy0 : TR h w m y0 (enc ((2:ℤ)^w) h Lb Y0 * (((2:ℤ)^w)^h + 1)))
    (hy1 : TR h w m y1 (enc ((2:ℤ)^w) h Lb Y1 * (((2:ℤ)^w)^h + 1)))
    (hy2 : TR h w m y2 (enc ((2:ℤ)^w) h Lb Y2 * (((2:ℤ)^w)^h + 1)))
    (eR : R = kRe h La Lb s1 s2 X0 X1 Y0 Y1) (eJ : J = kIm h La Lb s1 s2 s3 X0 X1 X2 Y0 Y1 Y2)
    (S : KS h w m La Lb X0 X1 X2 Y0 Y1 Y2) (hR : DR h w m R) (hJ : DR h w m J) (k : ℕ → ℕ → α) :
    Pilot.ChainH.kara ms (ChainG.mhW h w m) (cdW h w m) x0 x1 x2 y0 y1 y2 s1 s2 s3 k =
      k (enc (2^w) h m (bz w R)) (enc (2^w) h m (bz w J)) := by
  subst eR eJ
  have F1 : (x0 * y0 + ms) &&& ChainG.mhW h w m = enc (2^w) h m (bz w (fpd h La Lb X0 Y0)) :=
    fold_signed hw hh (tr_congr (tr_mul hx0 hy0) (prod_lanes h w m La Lb X0 Y0)) S.s0 hms
  have F2 : (x1 * y1 + ms) &&& ChainG.mhW h w m = enc (2^w) h m (bz w (fpd h La Lb X1 Y1)) :=
    fold_signed hw hh (tr_congr (tr_mul hx1 hy1) (prod_lanes h w m La Lb X1 Y1)) S.s1 hms
  have F3 : (x2 * y2 + ms) &&& ChainG.mhW h w m = enc (2^w) h m (bz w (fpd h La Lb X2 Y2)) :=
    fold_signed hw hh (tr_congr (tr_mul hx2 hy2) (prod_lanes h w m La Lb X2 Y2)) S.s2 hms
  have RE := comb2_bias hw s1 s2 F1 F2 (sb_low S.s0) (sb_low S.s1) (kRe h La Lb s1 s2 X0 X1 Y0 Y1)
    (fun l s => rfl) hR
  have IM := comb3n_bias hw s3 s1 s2 F3 F1 F2 (sb_low S.s2) (sb_low S.s0) (sb_low S.s1)
    (kIm h La Lb s1 s2 s3 X0 X1 X2 Y0 Y1 Y2) (fun l s => rfl) hJ
  simp only [Pilot.ChainH.kara, ChainUW.natStrict_eq]
  rw [RE, IM]
structure CSX (h w : ℕ) (m : ChainG.Len) (cs : Pilot.ChainH.CS) : Prop where
  cd2 : cs.cd2 = cdW h w m.m2
  cd3 : cs.cd3 = cdW h w m.m3
  cd5 : cs.cd5 = cdW h w m.m5
  cd6 : cs.cd6 = cdW h w m.m6
  cd7 : cs.cd7 = cdW h w m.m7
  p24 : cs.p24 = pW h w m.m4
theorem csRaw_okX (h w : ℕ) (hw : 0 < w) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (h3 : m.m3 ≤ m.m2) (h4 : m.m4 ≤ m.m2) (h5 : m.m5 ≤ m.m2) (h6 : m.m6 ≤ m.m2) (h7 : m.m7 ≤ m.m2) :
    CSX h w m (csRaw h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7) := by
  have e1 : onwR h w m.m2 = packed (2*h*w) m.m2 (fun _ => 1) := one_eq (2*h*w) m.m2 hlb
  have hC : onwR h w m.m2 * Pilot.ChainH.patCd h w = cdW h w m.m2 := by
    rw [e1, one_mul_const]
    try rfl
  have sC : ∀ mk, mk ≤ m.m2 → (onwR h w m.m2 * Pilot.ChainH.patCd h w) >>> ((m.m2 - mk) * (2*h*w)) =
      cdW h w mk := by
    intro mk hk
    rw [hC]
    exact shr_const (2*h*w) m.m2 mk (Pilot.ChainH.patCd h w) (patCd_lt h w hw) hk
  exact ⟨hC, sC _ h3, sC _ h5, sC _ h6, sC _ h7, shl_pw h w m.m4⟩
structure CIn where
  n0 : ℕ
  nw : ℕ
  nr : ℕ
  na : ℕ
  nm : ℕ
  p0r : ℕ → ℕ → ℤ
  p0i : ℕ → ℕ → ℤ
  p0s : ℕ → ℕ → ℤ
  wvr : ℕ → ℕ → ℤ
  wvi : ℕ → ℕ → ℤ
  wvs : ℕ → ℕ → ℤ
  r1s : ℕ → ℕ → ℤ
  r1d : ℕ → ℕ → ℤ
  r1r : ℕ → ℕ → ℤ
  r1i : ℕ → ℕ → ℤ
  avr : ℕ → ℕ → ℤ
  avi : ℕ → ℕ → ℤ
  avs : ℕ → ℕ → ℤ
  amr : ℕ → ℕ → ℤ
  ami : ℕ → ℕ → ℤ
  ams : ℕ → ℕ → ℤ
structure CW (h w : ℕ) (m : ChainG.Len) (o : Pilot.ChainH.GOps) (I : CIn) : Prop where
  P0r : TR h w m.m2 o.P0r (enc ((2:ℤ)^w) h I.n0 I.p0r)
  P0i : TR h w m.m2 o.P0i (enc ((2:ℤ)^w) h I.n0 I.p0i)
  P0s : TR h w m.m2 o.P0s (enc ((2:ℤ)^w) h I.n0 I.p0s)
  Wcr : TR h w m.m2 o.Wcr (enc ((2:ℤ)^w) h I.nw I.wvr * (((2:ℤ)^w)^h + 1))
  Wci : TR h w m.m2 o.Wci (enc ((2:ℤ)^w) h I.nw I.wvi * (((2:ℤ)^w)^h + 1))
  Wcs : TR h w m.m2 o.Wcs (enc ((2:ℤ)^w) h I.nw I.wvs * (((2:ℤ)^w)^h + 1))
  R1s : TR h w m.m2 o.R1s (enc ((2:ℤ)^w) h I.nr I.r1s)
  R1dcT : TR h w m.m2 o.R1dcT (enc ((2:ℤ)^w) h (1 + I.nr) (lsh I.r1d) * (((2:ℤ)^w)^h + 1))
  R1r : TR h w m.m2 o.R1r (enc ((2:ℤ)^w) h I.nr I.r1r)
  R1i2cT : TR h w m.m2 o.R1i2cT (enc ((2:ℤ)^w) h (1 + I.nr) (lsh I.r1i) * (((2:ℤ)^w)^h + 1))
  AcTr : TR h w m.m4 o.AcTr (enc ((2:ℤ)^w) h (1 + I.na) (lsh I.avr) * (((2:ℤ)^w)^h + 1))
  AcTi : TR h w m.m4 o.AcTi (enc ((2:ℤ)^w) h (1 + I.na) (lsh I.avi) * (((2:ℤ)^w)^h + 1))
  AcTs : TR h w m.m4 o.AcTs (enc ((2:ℤ)^w) h (1 + I.na) (lsh I.avs) * (((2:ℤ)^w)^h + 1))
  Amcr : TR h w m.m2 o.Amcr (enc ((2:ℤ)^w) h I.nm I.amr * (((2:ℤ)^w)^h + 1))
  Amci : TR h w m.m2 o.Amci (enc ((2:ℤ)^w) h I.nm I.ami * (((2:ℤ)^w)^h + 1))
  Amcs : TR h w m.m2 o.Amcs (enc ((2:ℤ)^w) h I.nm I.ams * (((2:ℤ)^w)^h + 1))
def er2 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) : ℕ → ℕ → ℤ := fun l s =>
  sgv (Pilot.ChainH.sx g.P0r g.Wcr) (fpd h I.n0 I.nw I.p0r I.wvr l s) -
    sgv (Pilot.ChainH.sx g.P0i g.Wci) (fpd h I.n0 I.nw I.p0i I.wvi l s) +
    sgv (Pilot.ChainH.sx g.R1s g.R1dcT) (fpd h I.nr (1 + I.nr) I.r1s (lsh I.r1d) l s)
def ei2 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) : ℕ → ℕ → ℤ := fun l s =>
  sgv (Pilot.ChainH.sx g.P0s g.Wcs) (fpd h I.n0 I.nw I.p0s I.wvs l s) -
    sgv (Pilot.ChainH.sx g.P0r g.Wcr) (fpd h I.n0 I.nw I.p0r I.wvr l s) -
    sgv (Pilot.ChainH.sx g.P0i g.Wci) (fpd h I.n0 I.nw I.p0i I.wvi l s) +
    sgv (Pilot.ChainH.sx g.R1r g.R1i2cT) (fpd h I.nr (1 + I.nr) I.r1r (lsh I.r1i) l s)
def cre3 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kRe h m.m2 I.nm g.Amcr g.Amci (er2 h g I) (ei2 h g I) I.amr I.ami
def cim3 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kIm h m.m2 I.nm g.Amcr g.Amci g.Amcs (er2 h g I) (ei2 h g I) (zadd (er2 h g I) (ei2 h g I)) I.amr I.ami I.ams
def cre4 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  fpd h m.m4 m.m4 (zadd (er2 h g I) (ei2 h g I)) (zsub (er2 h g I) (ei2 h g I))
def cim4 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  fpd h m.m4 m.m4 (er2 h g I) (zdbl (ei2 h g I))
def cre5 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kRe h m.m4 (1 + I.na) g.AcTr g.AcTi (cre4 h g I m) (cim4 h g I m) (lsh I.avr) (lsh I.avi)
def cim5 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kIm h m.m4 (1 + I.na) g.AcTr g.AcTi g.AcTs (cre4 h g I m) (cim4 h g I m)
    (zadd (cre4 h g I m) (cim4 h g I m)) (lsh I.avr) (lsh I.avi) (lsh I.avs)
def cre6 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kRe h m.m6 m.m6 true true (cre4 h g I m) (cim4 h g I m) (er2 h g I) (ei2 h g I)
def cim6 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kIm h m.m6 m.m6 true true true (cre4 h g I m) (cim4 h g I m) (zadd (cre4 h g I m) (cim4 h g I m))
    (er2 h g I) (ei2 h g I) (zadd (er2 h g I) (ei2 h g I))
def cre7 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kRe h m.m7 m.m7 true true (cre5 h g I m) (cim5 h g I m) (er2 h g I) (ei2 h g I)
def cim7 (h : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : ℕ → ℕ → ℤ :=
  kIm h m.m7 m.m7 true true true (cre5 h g I m) (cim5 h g I m) (zadd (cre5 h g I m) (cim5 h g I m))
    (er2 h g I) (ei2 h g I) (zadd (er2 h g I) (ei2 h g I))
structure SOKC (h w : ℕ) (g : Pilot.ChainH.GSg) (I : CIn) (m : ChainG.Len) : Prop where
  a1 : SB h w m.m2 (fpg h I.n0 I.nw I.p0r I.wvr) (fpd h I.n0 I.nw I.p0r I.wvr)
  a2 : SB h w m.m2 (fpg h I.n0 I.nw I.p0i I.wvi) (fpd h I.n0 I.nw I.p0i I.wvi)
  a3 : SB h w m.m2 (fpg h I.n0 I.nw I.p0s I.wvs) (fpd h I.n0 I.nw I.p0s I.wvs)
  b1 : SB h w m.m2 (fpg h I.nr (1 + I.nr) I.r1s (lsh I.r1d)) (fpd h I.nr (1 + I.nr) I.r1s (lsh I.r1d))
  b2 : SB h w m.m2 (fpg h I.nr (1 + I.nr) I.r1r (lsh I.r1i)) (fpd h I.nr (1 + I.nr) I.r1r (lsh I.r1i))
  e2r : ∀ l < m.m2, ∀ s < h, -(2:ℤ)^(w-1) ≤ er2 h g I l s
  e2i : ∀ l < m.m2, ∀ s < h, -(2:ℤ)^(w-1) ≤ ei2 h g I l s
  k3 : KS h w m.m3 m.m2 I.nm (er2 h g I) (ei2 h g I) (zadd (er2 h g I) (ei2 h g I)) I.amr I.ami I.ams
  d3r : DR h w m.m3 (cre3 h g I m)
  d3i : DR h w m.m3 (cim3 h g I m)
  s4r : SB h w m.m4 (fpg h m.m4 m.m4 (zadd (er2 h g I) (ei2 h g I)) (zsub (er2 h g I) (ei2 h g I)))
    (cre4 h g I m)
  s4i : SB h w m.m4 (fpg h m.m4 m.m4 (er2 h g I) (zdbl (ei2 h g I))) (cim4 h g I m)
  k5 : KS h w m.m5 m.m4 (1 + I.na) (cre4 h g I m) (cim4 h g I m) (zadd (cre4 h g I m) (cim4 h g I m))
    (lsh I.avr) (lsh I.avi) (lsh I.avs)
  d5r : DR h w m.m5 (cre5 h g I m)
  d5i : DR h w m.m5 (cim5 h g I m)
  k6 : KS h w m.m6 m.m6 m.m6 (cre4 h g I m) (cim4 h g I m) (zadd (cre4 h g I m) (cim4 h g I m))
    (er2 h g I) (ei2 h g I) (zadd (er2 h g I) (ei2 h g I))
  d6r : DR h w m.m6 (cre6 h g I m)
  d6i : DR h w m.m6 (cim6 h g I m)
  k7 : KS h w m.m7 m.m7 m.m7 (cre5 h g I m) (cim5 h g I m) (zadd (cre5 h g I m) (cim5 h g I m))
    (er2 h g I) (ei2 h g I) (zadd (er2 h g I) (ei2 h g I))
  d7r : DR h w m.m7 (cre7 h g I m)
  d7i : DR h w m.m7 (cim7 h g I m)
theorem lev4_re {h w m2 m4 vr vi ms : ℕ} (hw : 0 < w) (hh : 0 < h) (o4 : m4 ≤ m2) {Er Ei : ℕ → ℕ → ℤ}
    (tr : TR h w m2 vr (enc ((2:ℤ)^w) h m2 Er)) (ti : TR h w m2 vi (enc ((2:ℤ)^w) h m2 Ei))
    (hms : Nat.mod ms (2^(2*h*w*m4)) = msW h w m4)
    (S : SB h w m4 (fpg h m4 m4 (zadd Er Ei) (zsub Er Ei)) (fpd h m4 m4 (zadd Er Ei) (zsub Er Ei)))
    (R : ℕ → ℕ → ℤ) (eR : R = fpd h m4 m4 (zadd Er Ei) (zsub Er Ei)) :
    (((vr + vi) &&& lmW h w m4) * ((((vr &&& lmW h w m4) + pW h w m4) - (vi &&& lmW h w m4)) *
      Pilot.ChainH.cm h w) + ms) &&& ChainG.mhW h w m4 = enc (2^w) h m4 (bz w R) := by
  subst eR
  have tr4 : TR h w m4 (vr &&& lmW h w m4) (enc ((2:ℤ)^w) h m4 Er) :=
    tr_congr (tr_low o4 tr) (enc_trunc h w o4 _)
  have ti4 : TR h w m4 vi (enc ((2:ℤ)^w) h m4 Ei) := tr_congr (tr_mono o4 ti) (enc_trunc h w o4 _)
  have ts2 : TR h w m2 (vr + vi) (enc ((2:ℤ)^w) h m2 (zadd Er Ei)) :=
    tr_eq (tr_add tr ti) (enc_add _ _ _ _ _)
  have ts4 : TR h w m4 ((vr + vi) &&& lmW h w m4) (enc ((2:ℤ)^w) h m4 (zadd Er Ei)) :=
    tr_congr (tr_low o4 ts2) (enc_trunc h w o4 _)
  have td4 : TR h w m4 (((vr &&& lmW h w m4) + pW h w m4) - (vi &&& lmW h w m4))
      (enc ((2:ℤ)^w) h m4 (zsub Er Ei)) :=
    tr_eq (tr_subp tr4 ti4) (enc_sub _ _ _ _ _)
  have t := tr_congr (tr_mul ts4 (tr_mul td4 (tr_cm h w m4)))
    (prod_lanes h w m4 m4 m4 (zadd Er Ei) (zsub Er Ei))
  exact fold_signed hw hh t S hms
theorem lev4_im {h w m2 m4 vr vi ms : ℕ} (hw : 0 < w) (hh : 0 < h) (o4 : m4 ≤ m2) {Er Ei : ℕ → ℕ → ℤ}
    (tr : TR h w m2 vr (enc ((2:ℤ)^w) h m2 Er)) (ti : TR h w m2 vi (enc ((2:ℤ)^w) h m2 Ei))
    (hms : Nat.mod ms (2^(2*h*w*m4)) = msW h w m4)
    (S : SB h w m4 (fpg h m4 m4 Er (zdbl Ei)) (fpd h m4 m4 Er (zdbl Ei)))
    (R : ℕ → ℕ → ℤ) (eR : R = fpd h m4 m4 Er (zdbl Ei)) :
    ((vr &&& lmW h w m4) * ((vi &&& lmW h w m4) * (2 * Pilot.ChainH.cm h w)) + ms) &&& ChainG.mhW h w m4 =
      enc (2^w) h m4 (bz w R) := by
  subst eR
  have tr4 : TR h w m4 (vr &&& lmW h w m4) (enc ((2:ℤ)^w) h m4 Er) :=
    tr_congr (tr_low o4 tr) (enc_trunc h w o4 _)
  have ti4 : TR h w m4 (vi &&& lmW h w m4) (enc ((2:ℤ)^w) h m4 Ei) :=
    tr_congr (tr_low o4 ti) (enc_trunc h w o4 _)
  have t2 : TR h w m4 2 2 := by
    first
    | exact Int.ModEq.refl _
    | (unfold TR; norm_num)
    | (unfold TR; exact_mod_cast Int.ModEq.refl (2:ℤ))
  have tp : TR h w m4 ((vr &&& lmW h w m4) * ((vi &&& lmW h w m4) * (2 * Pilot.ChainH.cm h w)))
      (enc ((2:ℤ)^w) h m4 Er * (enc ((2:ℤ)^w) h m4 (zdbl Ei) * (((2:ℤ)^w)^h + 1))) := by
    have e : enc ((2:ℤ)^w) h m4 (zdbl Ei) = 2 * enc ((2:ℤ)^w) h m4 Ei := (enc_smul ((2:ℤ)^w) 2 h m4 Ei).symm
    rw [e]
    have q := tr_mul tr4 (tr_mul ti4 (tr_mul t2 (tr_cm h w m4)))
    exact tr_eq q (by ring)
  exact fold_signed hw hh (tr_congr tp (prod_lanes h w m4 m4 m4 Er (zdbl Ei))) S hms
set_option maxHeartbeats 4000000 in
theorem chainC_spec {α : Type} (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (cs : Pilot.ChainH.CS) (m : ChainG.Len)
    (hc : CSR h w m cs) (hx : CSX h w m cs) (o : Pilot.ChainH.GOps) (g : Pilot.ChainH.GSg) (I : CIn)
    (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : CW h w m o I) (S : SOKC h w g I m) :
    ∃ vr2 vi2 : ℕ, ((vr2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (er2 h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      ((vi2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (ei2 h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      Pilot.ChainH.chainC h cs w o g k =
        k [vr2, vi2, enc (2^w) h m.m3 (bz w (cre3 h g I m)), enc (2^w) h m.m3 (bz w (cim3 h g I m)),
           enc (2^w) h m.m4 (bz w (cre4 h g I m)), enc (2^w) h m.m4 (bz w (cim4 h g I m)),
           enc (2^w) h m.m5 (bz w (cre5 h g I m)), enc (2^w) h m.m5 (bz w (cim5 h g I m)),
           enc (2^w) h m.m6 (bz w (cre6 h g I m)), enc (2^w) h m.m6 (bz w (cim6 h g I m)),
           enc (2^w) h m.m7 (bz w (cre7 h g I m)), enc (2^w) h m.m7 (bz w (cim7 h g I m))] := by
  have F1 : (o.P0r * o.Wcr + msW h w m.m2) &&& ChainG.mhW h w m.m2 =
      enc (2^w) h m.m2 (bz w (fpd h I.n0 I.nw I.p0r I.wvr)) :=
    fold_signed hw hh (tr_congr (tr_mul W.P0r W.Wcr) (prod_lanes h w m.m2 I.n0 I.nw I.p0r I.wvr)) S.a1
      (msW_mod hw (le_refl m.m2))
  have F2 : (o.P0i * o.Wci + msW h w m.m2) &&& ChainG.mhW h w m.m2 =
      enc (2^w) h m.m2 (bz w (fpd h I.n0 I.nw I.p0i I.wvi)) :=
    fold_signed hw hh (tr_congr (tr_mul W.P0i W.Wci) (prod_lanes h w m.m2 I.n0 I.nw I.p0i I.wvi)) S.a2
      (msW_mod hw (le_refl m.m2))
  have F3 : (o.P0s * o.Wcs + msW h w m.m2) &&& ChainG.mhW h w m.m2 =
      enc (2^w) h m.m2 (bz w (fpd h I.n0 I.nw I.p0s I.wvs)) :=
    fold_signed hw hh (tr_congr (tr_mul W.P0s W.Wcs) (prod_lanes h w m.m2 I.n0 I.nw I.p0s I.wvs)) S.a3
      (msW_mod hw (le_refl m.m2))
  have G1 : (o.R1s * o.R1dcT + msW h w m.m2) &&& ChainG.mhW h w m.m2 =
      enc (2^w) h m.m2 (bz w (fpd h I.nr (1 + I.nr) I.r1s (lsh I.r1d))) :=
    fold_signed hw hh (tr_congr (tr_mul W.R1s W.R1dcT) (prod_lanes h w m.m2 I.nr (1 + I.nr) I.r1s (lsh I.r1d)))
      S.b1 (msW_mod hw (le_refl m.m2))
  have G2 : (o.R1r * o.R1i2cT + msW h w m.m2) &&& ChainG.mhW h w m.m2 =
      enc (2^w) h m.m2 (bz w (fpd h I.nr (1 + I.nr) I.r1r (lsh I.r1i))) :=
    fold_signed hw hh (tr_congr (tr_mul W.R1r W.R1i2cT) (prod_lanes h w m.m2 I.nr (1 + I.nr) I.r1r (lsh I.r1i)))
      S.b2 (msW_mod hw (le_refl m.m2))
  have V1 := comb3_twos hw rfl (Pilot.ChainH.sx g.P0r g.Wcr) (Pilot.ChainH.sx g.P0i g.Wci)
    (Pilot.ChainH.sx g.R1s g.R1dcT) F1 F2 G1 (sb_low S.a1) (sb_low S.a2) (sb_low S.b1) (er2 h g I)
    (fun l s => rfl) S.e2r
  have V2 := comb4_twos hw rfl (Pilot.ChainH.sx g.P0s g.Wcs) (Pilot.ChainH.sx g.P0r g.Wcr)
    (Pilot.ChainH.sx g.P0i g.Wci) (Pilot.ChainH.sx g.R1r g.R1i2cT) F3 F1 F2 G2 (sb_low S.a3) (sb_low S.a1)
    (sb_low S.a2) (sb_low S.b2) (ei2 h g I) (fun l s => rfl) S.e2i
  refine ⟨_, _, V1, V2, ?_⟩
  simp only [Pilot.ChainH.chainC, ChainUW.natStrict_eq]
  simp only [hc.mh2, hc.mh3, hc.mh4, hc.mh5, hc.mh6, hc.mh7, hc.ms2, hc.ms6, hc.p22, hc.lm4, hc.lm6, hc.lm7,
    hc.k24, hc.k27, hx.cd2, hx.cd3, hx.cd5, hx.cd6, hx.cd7, hx.p24]
  have tvr2 := tr_of_cast V1
  have tvi2 := tr_of_cast V2
  have F4r := lev4_re hw hh o4 tvr2 tvi2 (msW_mod hw o4) S.s4r (cre4 h g I m) rfl
  have F4i := lev4_im hw hh o4 tvr2 tvi2 (msW_mod hw o4) S.s4i (cim4 h g I m) rfl
  simp only [F4r, F4i]
  have ts2 : TR h w m.m2 _ (enc ((2:ℤ)^w) h m.m2 (zadd (er2 h g I) (ei2 h g I))) :=
    tr_eq (tr_add tvr2 tvi2) (enc_add _ _ _ _ _)
  have K3 := kara_spec (α := α) hw hh g.Amcr g.Amci g.Amcs (cre3 h g I m) (cim3 h g I m) (msW_mod hw o3)
    (tr_mono o3 tvr2) (tr_mono o3 tvi2) (tr_mono o3 ts2) (tr_mono o3 W.Amcr) (tr_mono o3 W.Amci)
    (tr_mono o3 W.Amcs) rfl rfl S.k3 S.d3r S.d3i
  simp only [K3]
  have tw4r : TR h w m.m4 (enc (2^w) h m.m4 (bz w (cre4 h g I m)) + kW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (cre4 h g I m)) := bias_twos hw rfl (sb_low S.s4r)
  have tw4i : TR h w m.m4 (enc (2^w) h m.m4 (bz w (cim4 h g I m)) + kW h w m.m4)
      (enc ((2:ℤ)^w) h m.m4 (cim4 h g I m)) := bias_twos hw rfl (sb_low S.s4i)
  have tw4s : TR h w m.m4 _ (enc ((2:ℤ)^w) h m.m4 (zadd (cre4 h g I m) (cim4 h g I m))) :=
    tr_eq (tr_add tw4r tw4i) (enc_add _ _ _ _ _)
  have K5 := kara_spec (α := α) hw hh g.AcTr g.AcTi g.AcTs (cre5 h g I m) (cim5 h g I m)
    (msW_mod hw (o5.trans o4)) (tr_mono o5 tw4r) (tr_mono o5 tw4i) (tr_mono o5 tw4s) (tr_mono o5 W.AcTr)
    (tr_mono o5 W.AcTi) (tr_mono o5 W.AcTs) rfl rfl S.k5 S.d5r S.d5i
  simp only [K5]
  have tv4r : TR h w m.m4 _ (enc ((2:ℤ)^w) h m.m4 (er2 h g I)) := tr_congr (tr_low o4 tvr2) (enc_trunc h w o4 _)
  have tv4i : TR h w m.m4 _ (enc ((2:ℤ)^w) h m.m4 (ei2 h g I)) := tr_congr (tr_low o4 tvi2) (enc_trunc h w o4 _)
  have tv4s : TR h w m.m4 _ (enc ((2:ℤ)^w) h m.m4 (zadd (er2 h g I) (ei2 h g I))) :=
    tr_congr (tr_low o4 ts2) (enc_trunc h w o4 _)
  have tv6r : TR h w m.m6 _ (enc ((2:ℤ)^w) h m.m6 (er2 h g I)) := tr_congr (tr_low o6 tv4r) (enc_trunc h w o6 _)
  have tv6i : TR h w m.m6 _ (enc ((2:ℤ)^w) h m.m6 (ei2 h g I)) := tr_congr (tr_low o6 tv4i) (enc_trunc h w o6 _)
  have tv6s : TR h w m.m6 _ (enc ((2:ℤ)^w) h m.m6 (zadd (er2 h g I) (ei2 h g I))) :=
    tr_congr (tr_low o6 tv4s) (enc_trunc h w o6 _)
  have tx6r : TR h w m.m6 _ (enc ((2:ℤ)^w) h m.m6 (cre4 h g I m)) := tr_congr (tr_low o6 tw4r) (enc_trunc h w o6 _)
  have tx6i : TR h w m.m6 _ (enc ((2:ℤ)^w) h m.m6 (cim4 h g I m)) := tr_congr (tr_low o6 tw4i) (enc_trunc h w o6 _)
  have tx6s : TR h w m.m6 _ (enc ((2:ℤ)^w) h m.m6 (zadd (cre4 h g I m) (cim4 h g I m))) :=
    tr_congr (tr_low o6 tw4s) (enc_trunc h w o6 _)
  have K6 := kara_spec (α := α) hw hh true true true (cre6 h g I m) (cim6 h g I m) (msW_mod hw (le_refl m.m6))
    tx6r tx6i tx6s (tr_mul tv6r (tr_cm h w m.m6)) (tr_mul tv6i (tr_cm h w m.m6)) (tr_mul tv6s (tr_cm h w m.m6))
    rfl rfl S.k6 S.d6r S.d6i
  simp only [K6]
  have hb5r : ∀ l < m.m7, ∀ s < h, bz w (cre5 h g I m) l s < 2^w :=
    fun l hl s hs => bz_lt hw (S.d5r l (by omega) s hs).1 (S.d5r l (by omega) s hs).2
  have hb5i : ∀ l < m.m7, ∀ s < h, bz w (cim5 h g I m) l s < 2^w :=
    fun l hl s hs => bz_lt hw (S.d5i l (by omega) s hs).1 (S.d5i l (by omega) s hs).2
  have f57r : enc (2^w) h m.m5 (bz w (cre5 h g I m)) &&& ChainG.mhW h w m.m7 =
      enc (2^w) h m.m7 (bz w (cre5 h g I m)) :=
    enc_and_mh w h m.m5 m.m7 hw hh _ hb5r (fun l h1 h2 => absurd h2 (by omega))
  have f57i : enc (2^w) h m.m5 (bz w (cim5 h g I m)) &&& ChainG.mhW h w m.m7 =
      enc (2^w) h m.m7 (bz w (cim5 h g I m)) :=
    enc_and_mh w h m.m5 m.m7 hw hh _ hb5i (fun l h1 h2 => absurd h2 (by omega))
  simp only [f57r, f57i]
  have tx7r : TR h w m.m7 (enc (2^w) h m.m7 (bz w (cre5 h g I m)) + kW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 (cre5 h g I m)) := bias_twos hw rfl (fun l hl s hs => (S.d5r l (by omega) s hs).1)
  have tx7i : TR h w m.m7 (enc (2^w) h m.m7 (bz w (cim5 h g I m)) + kW h w m.m7)
      (enc ((2:ℤ)^w) h m.m7 (cim5 h g I m)) := bias_twos hw rfl (fun l hl s hs => (S.d5i l (by omega) s hs).1)
  have tx7s : TR h w m.m7 _ (enc ((2:ℤ)^w) h m.m7 (zadd (cre5 h g I m) (cim5 h g I m))) :=
    tr_eq (tr_add tx7r tx7i) (enc_add _ _ _ _ _)
  have tv7r : TR h w m.m7 _ (enc ((2:ℤ)^w) h m.m7 (er2 h g I)) := tr_congr (tr_low o7 tv6r) (enc_trunc h w o7 _)
  have tv7i : TR h w m.m7 _ (enc ((2:ℤ)^w) h m.m7 (ei2 h g I)) := tr_congr (tr_low o7 tv6i) (enc_trunc h w o7 _)
  have tv7s : TR h w m.m7 _ (enc ((2:ℤ)^w) h m.m7 (zadd (er2 h g I) (ei2 h g I))) :=
    tr_congr (tr_low o7 tv6s) (enc_trunc h w o7 _)
  have K7 := kara_spec (α := α) hw hh true true true (cre7 h g I m) (cim7 h g I m) (msW_mod hw o7)
    tx7r tx7i tx7s (tr_mul tv7r (tr_cm h w m.m7)) (tr_mul tv7i (tr_cm h w m.m7)) (tr_mul tv7s (tr_cm h w m.m7))
    rfl rfl S.k7 S.d7r S.d7i
  simp only [K7]
  try rfl
theorem chainC_cst {α : Type} (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (o : Pilot.ChainH.GOps) (g : Pilot.ChainH.GSg) (I : CIn) (k : List ℕ → α)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : CW h w m o I) (S : SOKC h w g I m) :
    ∃ vr2 vi2 : ℕ, ((vr2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (er2 h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      ((vi2 : ℕ) : ℤ) = enc ((2:ℤ)^w) h m.m2 (ei2 h g I) + (2:ℤ)^(2*h*w*m.m2) ∧
      Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (fun cs => Pilot.ChainH.chainC h cs w o g k) =
        k [vr2, vi2, enc (2^w) h m.m3 (bz w (cre3 h g I m)), enc (2^w) h m.m3 (bz w (cim3 h g I m)),
           enc (2^w) h m.m4 (bz w (cre4 h g I m)), enc (2^w) h m.m4 (bz w (cim4 h g I m)),
           enc (2^w) h m.m5 (bz w (cre5 h g I m)), enc (2^w) h m.m5 (bz w (cim5 h g I m)),
           enc (2^w) h m.m6 (bz w (cre6 h g I m)), enc (2^w) h m.m6 (bz w (cim6 h g I m)),
           enc (2^w) h m.m7 (bz w (cre7 h g I m)), enc (2^w) h m.m7 (bz w (cim7 h g I m))] := by
  rw [cstS_spec]
  exact chainC_spec h w hw hh _ m (csRaw_ok h w hw hlb m o3 o4 (by omega) (by omega) (by omega))
    (csRaw_okX h w hw hlb m o3 o4 (by omega) (by omega) (by omega)) o g I k o3 o4 o5 o6 o7 o75 W S
end CutSound.ChainC
end
section
noncomputable section
namespace CutSound.LaneG
open Finset
section Inv
variable {G : Type*} [Fintype G] [DecidableEq G]
def prj (sl : G → ℕ) (c : G → ℤ) (F : G → ℕ → ℕ) (L b : ℕ) : ℤ :=
  ∑ x ∈ univ.filter (fun x : G => sl x = b), c x * (F x L : ℤ)
def Orth (sl : G → ℕ) (J N : ℕ) (ch k : ℕ → G → ℤ) : Prop :=
  ∀ x0 x : G, sl x = sl x0 → ∑ j ∈ range J, k j x0 * ch j x = if x = x0 then (N : ℤ) else 0
theorem invG {sl : G → ℕ} {J N : ℕ} {ch k : ℕ → G → ℤ} (hO : Orth sl J N ch k) (F : G → ℕ → ℕ) (x0 : G)
    (L : ℕ) : (N : ℤ) * (F x0 L : ℤ) = ∑ j ∈ range J, k j x0 * prj sl (ch j) F L (sl x0) := by
  unfold prj
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ x ∈ univ.filter (fun x : G => sl x = sl x0),
      ∑ j ∈ range J, k j x0 * (ch j x * (F x L : ℤ)) = (if x = x0 then (N : ℤ) else 0) * (F x L : ℤ) := by
    intro x hx
    rw [← hO x0 x (Finset.mem_filter.mp hx).2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_eq_single x0]
  · simp
  · intro x _ hne
    simp [hne]
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ x0, rfl⟩)).elim
def LaneF (sl : G → ℕ) (J N : ℕ) (k : ℕ → G → ℤ) (cf : ℕ → ℤ) (x0 : G) (bs n : ℕ) (X : ℕ → ℕ → ℕ → ℤ) :
    Prop :=
  ∀ l < n, (N : ℤ) * cf (bs + l) = ∑ j ∈ range J, k j x0 * X j l (sl x0)
theorem lane_of {sl : G → ℕ} {J N : ℕ} {ch k : ℕ → G → ℤ} (hO : Orth sl J N ch k) {F : G → ℕ → ℕ}
    {cf : ℕ → ℤ} {x0 : G} (hcf : ∀ i, cf i = (F x0 i : ℤ)) {bs n : ℕ} {X : ℕ → ℕ → ℕ → ℤ}
    (hX : ∀ j < J, ∀ l < n, X j l (sl x0) = prj sl (ch j) F (bs + l) (sl x0)) :
    LaneF sl J N k cf x0 bs n X := by
  intro l hl
  rw [hcf, invG hO F x0 (bs + l)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hX j (Finset.mem_range.mp hj) l hl]
end Inv
def wval (J : ℕ) (p q d : ℕ → ℕ) (bp bq : ℕ) : ℤ :=
  ∑ j ∈ range J, ((p j : ℤ) - (q j : ℤ)) * (d j : ℤ) + ((bp : ℤ) - (bq : ℤ))
theorem bias_const (J : ℕ) (p q β : ℕ → ℕ) :
    ((∑ j ∈ range J, q j * β j : ℕ) : ℤ) - ((∑ j ∈ range J, p j * β j : ℕ) : ℤ) =
      ∑ j ∈ range J, ((q j : ℤ) - (p j : ℤ)) * (β j : ℤ) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
theorem wval_bias {J : ℕ} {p q d β : ℕ → ℕ} {X : ℕ → ℤ} (hd : ∀ j < J, (d j : ℤ) = X j + (β j : ℤ)) :
    wval J p q d (∑ j ∈ range J, q j * β j) (∑ j ∈ range J, p j * β j) =
      ∑ j ∈ range J, ((p j : ℤ) - (q j : ℤ)) * X j := by
  unfold wval
  rw [bias_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hd j (Finset.mem_range.mp hj)]
  ring
theorem word_lane {G : Type*} [Fintype G] [DecidableEq G] {sl : G → ℕ} {J N : ℕ} {k : ℕ → G → ℤ} {cf : ℕ → ℤ} {x0 : G} {bs n : ℕ}
    {X : ℕ → ℕ → ℕ → ℤ} (H : LaneF sl J N k cf x0 bs n X) {p q d β : ℕ → ℕ}
    (hc : ∀ j < J, (p j : ℤ) - (q j : ℤ) = k j x0) {l : ℕ} (hl : l < n)
    (hd : ∀ j < J, (d j : ℤ) = X j l (sl x0) + (β j : ℤ)) :
    wval J p q d (∑ j ∈ range J, q j * β j) (∑ j ∈ range J, p j * β j) = (N : ℤ) * cf (bs + l) := by
  rw [wval_bias hd, H l hl]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hc j (Finset.mem_range.mp hj)]
theorem bz_dig {w : ℕ} {X : ℕ → ℕ → ℤ} {l s : ℕ} (h : -(2:ℤ)^(w-1) ≤ X l s) :
    ((ChainR.bz w X l s : ℕ) : ℤ) = X l s + ((2^(w-1) : ℕ) : ℤ) := by
  rw [ChainR.bz_cast h]
  first
  | (push_cast; ring)
  | push_cast
  | norm_num
theorem toNat_pq (c : ℤ) : ((c.toNat : ℕ) : ℤ) - (((-c).toNat : ℕ) : ℤ) = c := by
  first
  | exact Int.toNat_sub_toNat_neg c
  | omega
theorem bias2 {h w m V MS : ℕ} {D : ℕ → ℕ → ℤ} (hw : 0 < w) (hh : 0 < h)
    (hV : (V : ℤ) = Layout.enc ((2:ℤ)^w) h m D + (2:ℤ)^(2*h*w*m)) (hD : ChainC.DR h w m D)
    (hMS : Nat.mod MS (2^(2*h*w*m)) = ChainR.msW h w m) :
    (V + MS) &&& ChainG.mhW h w m = Layout.enc (2^w) h m (ChainR.bz w D) := by
  have hT : ChainR.TR h w m V (Layout.lword ((2:ℤ)^w) h m (fun _ _ => 0) D) := by
    unfold ChainR.TR
    rw [← Layout.enc_eq_lword, hV]
    first
    | (apply Int.modEq_iff_dvd.mpr; exact ⟨-1, by ring⟩)
    | exact Int.add_emod_right _ _
    | (unfold Int.ModEq; simp)
  have hp : (0:ℤ) < 2^(w-1) := by positivity
  have hS : ChainR.SB h w m (fun _ _ => 0) D := fun l hl s hs =>
    ⟨⟨show -(2:ℤ)^(w-1) ≤ 0 by linarith, show (0:ℤ) < 2^(w-1) from hp⟩, hD l hl s hs⟩
  exact ChainR.fold_signed hw hh hT hS hMS
end CutSound.LaneG
end
end
section
noncomputable section
namespace CutSound.PagesL1
open Finset CutSound.Word
theorem natSum_eq (n : ℕ) (f : ℕ → ℕ) : Pilot.NodesL.natSum n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [Pilot.NodesL.natSum]
  | succ n ih =>
    show Pilot.NodesL.natSum n f + f n = _
    rw [ih, Finset.sum_range_succ]
theorem allBelow_spec (n : ℕ) (p : ℕ → Bool) : Pilot.NodesL.allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [Pilot.NodesL.allBelow]
  | succ n ih =>
    show (Pilot.NodesL.allBelow n p && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i < n
      · exact h1 i h
      · have e : i = n := by omega
        rw [e]
        exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
theorem dotL_eq : ∀ (a b : List ℤ) (J : ℕ), a.length = J → b.length = J →
    Pilot.NodesL.dotL a b = ∑ j ∈ range J, a.getD j 0 * b.getD j 0
  | [], _, J, ha, _ => by
    simp only [List.length_nil] at ha
    subst ha
    rw [Finset.sum_range_zero]
    rfl
  | _ :: _, [], J, ha, hb => by
    simp only [List.length_cons, List.length_nil] at ha hb
    omega
  | x :: xs, y :: ys, J, ha, hb => by
    simp only [List.length_cons] at ha hb
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    show x * y + Pilot.NodesL.dotL xs ys = _
    rw [dotL_eq xs ys J' (by omega) (by omega), Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
theorem orth_of {t : Pilot.NodesL.Tab} (h : t.orthB = true) :
    LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val) := by
  unfold Pilot.NodesL.Tab.orthB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hrows⟩, hor⟩ := h
  intro x0 x hs
  have hr := (allBelow_spec _ _).mp ((allBelow_spec _ _).mp hor x0.val x0.isLt) x.val x.isLt
  have r0 := (allBelow_spec _ _).mp hrows x0.val x0.isLt
  have r1 := (allBelow_spec _ _).mp hrows x.val x.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at r0 r1
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hr
  have hs' : t.slA x.val = t.slA x0.val := hs
  rcases hr with hr | hr
  · exact absurd hs' hr
  · rw [dotL_eq _ _ t.J r0.2 r1.1] at hr
    show ∑ j ∈ range t.J, t.kA j x0.val * t.chA j x.val = _
    unfold Pilot.NodesL.Tab.kA Pilot.NodesL.Tab.chA
    rw [hr]
    by_cases hx : x = x0
    · rw [if_pos hx, if_pos (congrArg Fin.val hx)]
    · rw [if_neg hx, if_neg (fun e => hx (Fin.ext e))]
theorem packed_fsum (w n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ j ∈ s, packed w n (f j) = packed w n (fun L => ∑ j ∈ s, f j L) := by
  simp only [packed, word, Finset.sum_mul]
  exact Finset.sum_comm
theorem lin_packed {n J : ℕ} {Ds : List ℕ} {d : ℕ → ℕ → ℕ} (hD : ∀ j < J, Ds.getD j 0 = packed 96 n (d j))
    (a : ℕ → ℕ) : ∑ j ∈ range J, a j * Ds.getD j 0 = packed 96 n (fun L => ∑ j ∈ range J, a j * d j L) := by
  have e : ∀ j ∈ range J, a j * Ds.getD j 0 = packed 96 n (fun L => a j * d j L) := fun j hj => by
    rw [hD j (Finset.mem_range.mp hj), scale_pack]
  rw [Finset.sum_congr rfl e]
  exact packed_fsum 96 n (range J) (fun j L => a j * d j L)
theorem classJ_packed {n beta : ℕ} {t : Pilot.NodesL.Tab} {x : ℕ} {Ds : List ℕ} {d : ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    (hD : ∀ j < t.J, Ds.getD j 0 = packed 96 n (d j))
    (hF : ∀ L < n, (F L : ℤ) = LaneG.wval t.J (fun j => (t.kA j x).toNat) (fun j => (-(t.kA j x)).toNat)
      (fun j => d j L) (∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta))
      (∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta))) :
    Pilot.NodesL.classJ n beta t x Ds = packed 96 n F := by
  have key : ∀ L < n,
      (((∑ j ∈ range t.J, (t.kA j x).toNat * d j L) +
        ∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta) : ℕ) : ℤ) -
      (((∑ j ∈ range t.J, (-(t.kA j x)).toNat * d j L) +
        ∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta) : ℕ) : ℤ) = (F L : ℤ) := by
    intro L hL
    rw [hF L hL]
    unfold LaneG.wval
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  unfold Pilot.NodesL.classJ
  simp only [ChainUW.natStrict_eq, natSum_eq]
  rw [lin_packed hD, lin_packed hD, PagesWord.pones, constant_eq 96 n _ (by norm_num),
    constant_eq 96 n _ (by norm_num), pack_add, pack_add, pack_sub]
  · refine pack_congr _ _ (fun L hL => ?_)
    show (∑ j ∈ range t.J, (t.kA j x).toNat * d j L +
        ∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta)) -
      (∑ j ∈ range t.J, (-(t.kA j x)).toNat * d j L +
        ∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta)) = F L
    have := key L hL
    omega
  · intro L hL
    show ∑ j ∈ range t.J, (-(t.kA j x)).toNat * d j L +
        ∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta) ≤
      ∑ j ∈ range t.J, (t.kA j x).toNat * d j L +
        ∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta)
    have := key L hL
    omega
end CutSound.PagesL1
end
end
section
noncomputable section
namespace CutSound.PagesL1b
open Finset CutSound.Word CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesL1
theorem getD_map_dflt {α β : Type} (f : α → β) {d : α} {d' : β} (hd : f d = d') :
    ∀ (l : List α) (j : ℕ), (l.map f).getD j d' = f (l.getD j d)
  | [], _ => by
    simp only [List.map_nil, List.getD_nil]
    exact hd.symm
  | _ :: _, 0 => by
    simp only [List.map_cons, List.getD_cons_zero]
  | _ :: l, j + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_dflt f hd l j
theorem getD_range' {β : Type} (f : ℕ → β) (d : β) :
    ∀ (n s j : ℕ), j < n → ((List.range' s n).map f).getD j d = f (s + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, 0, _ => by
    show ((s :: List.range' (s + 1) n).map f).getD 0 d = f (s + 0)
    rw [List.map_cons, List.getD_cons_zero, Nat.add_zero]
  | n + 1, s, j + 1, h => by
    show ((s :: List.range' (s + 1) n).map f).getD (j + 1) d = f (s + (j + 1))
    rw [List.map_cons, List.getD_cons_succ, getD_range' f d n (s + 1) j (by omega)]
    congr 1
    omega
theorem getD_map_range {β : Type} (f : ℕ → β) (d : β) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.range_eq_range', getD_range' f d n 0 j hj, Nat.zero_add]
theorem part_zero (p : ℕ) : Pilot.LinT.part p 0 = 0 := by
  unfold Pilot.LinT.part
  split <;> first | rfl | decide
theorem part_pq (v : ℤ) : (Pilot.LinT.part 0 v : ℤ) - (Pilot.LinT.part 1 v : ℤ) = v := by
  show ((v.toNat : ℕ) : ℤ) - (((-v).toNat : ℕ) : ℤ) = v
  exact LaneG.toNat_pq v
theorem mul_parts (u v : ℤ) :
    u * v = ((Pilot.LinT.part 0 u * Pilot.LinT.part 0 v + Pilot.LinT.part 1 u * Pilot.LinT.part 1 v : ℕ) : ℤ) -
      ((Pilot.LinT.part 0 u * Pilot.LinT.part 1 v + Pilot.LinT.part 1 u * Pilot.LinT.part 0 v : ℕ) : ℤ) := by
  have h1 := part_pq u
  have h2 := part_pq v
  push_cast
  linear_combination (-((Pilot.LinT.part 0 v : ℤ) - (Pilot.LinT.part 1 v : ℤ))) * h1 + (-u) * h2
theorem rowF_packed {r : List ℤ} {J : ℕ} (hr : r.length = J) (p : ℕ) :
    Pilot.NodesU.catW 32 (r.map (Pilot.LinT.part p)) =
      packed 32 J (fun j => Pilot.LinT.part p (r.getD j 0)) := by
  rw [catW_packed, List.length_map, hr]
  exact pack_congr _ _ (fun j _ => getD_map_dflt (Pilot.LinT.part p) (part_zero p) r j)
theorem catWR_packed (wd : ℕ) : ∀ l : List ℕ,
    Pilot.LinT.catWR wd l = packed wd l.length (fun j => l.getD (l.length - 1 - j) 0)
  | [] => by simp [Pilot.LinT.catWR, packed, word]
  | x :: xs => by
    show Pilot.LinT.catWR wd xs + (x <<< (wd * xs.length)) = _
    rw [catWR_packed wd xs, Nat.shiftLeft_eq, List.length_cons, Nat.add_sub_cancel]
    simp only [packed, word]
    rw [Finset.sum_range_succ, pow_mul, Nat.sub_self, List.getD_cons_zero]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    rw [show xs.length - j = xs.length - 1 - j + 1 by omega, List.getD_cons_succ]
theorem rowR_packed {r : List ℤ} {J : ℕ} (hr : r.length = J) (p : ℕ) :
    Pilot.LinT.catWR 32 (r.map (Pilot.LinT.part p)) =
      packed 32 J (fun j => Pilot.LinT.part p (r.getD (J - 1 - j) 0)) := by
  rw [catWR_packed, List.length_map, hr]
  exact pack_congr _ _ (fun j _ => getD_map_dflt (Pilot.LinT.part p) (part_zero p) r (J - 1 - j))
theorem matK_fld {t : Pilot.NodesL.Tab} {p x0 : ℕ} (hx0 : x0 < t.nc)
    (hrow : ∀ x < t.nc, (t.k.getD x []).length = t.J)
    (hb : ∀ x < t.nc, ∀ j < t.J, Pilot.LinT.part p (t.kA j x) < 256) :
    Pilot.NodesU.fld (32 * t.J) x0 (Pilot.LinT.matK t p) =
      packed 32 t.J (fun j => Pilot.LinT.part p (t.kA j x0)) := by
  have hrw : ∀ x < t.nc, Pilot.NodesU.catW 32 ((t.k.getD x []).map (Pilot.LinT.part p)) =
      packed 32 t.J (fun j => Pilot.LinT.part p (t.kA j x)) := fun x hx => rowF_packed (hrow x hx) p
  unfold Pilot.LinT.matK
  rw [fld_catW, getD_map_range _ _ hx0]
  · exact hrw x0 hx0
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx' := List.mem_range.mp hx
    show Pilot.NodesU.catW 32 ((t.k.getD x []).map (Pilot.LinT.part p)) < 2^(32 * t.J)
    rw [hrw x hx']
    exact packed_lt 32 t.J _ (fun j hj => lt_of_lt_of_le (hb x hx' j hj) (by norm_num))
  · rw [List.length_map, List.length_range]
    exact hx0
theorem matC_fld {t : Pilot.NodesL.Tab} {q x : ℕ} (hx : x < t.nc)
    (hrow : ∀ y < t.nc, (t.ch.getD y []).length = t.J)
    (hb : ∀ y < t.nc, ∀ j < t.J, Pilot.LinT.part q (t.chA j y) < 256) :
    Pilot.NodesU.fld (32 * t.J) x (Pilot.LinT.matC t q) =
      packed 32 t.J (fun j => Pilot.LinT.part q (t.chA (t.J - 1 - j) x)) := by
  have hrw : ∀ y < t.nc, Pilot.LinT.catWR 32 ((t.ch.getD y []).map (Pilot.LinT.part q)) =
      packed 32 t.J (fun j => Pilot.LinT.part q (t.chA (t.J - 1 - j) y)) := fun y hy => rowR_packed (hrow y hy) q
  unfold Pilot.LinT.matC
  rw [fld_catW, getD_map_range _ _ hx]
  · exact hrw x hx
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have hy' := List.mem_range.mp hy
    show Pilot.LinT.catWR 32 ((t.ch.getD y []).map (Pilot.LinT.part q)) < 2^(32 * t.J)
    rw [hrw y hy']
    exact packed_lt 32 t.J _ (fun j hj => lt_of_lt_of_le (hb y hy' (t.J - 1 - j) (by omega)) (by norm_num))
  · rw [List.length_map, List.length_range]
    exact hx
theorem dotW_eq {J : ℕ} {f g : ℕ → ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ 256) (hf : ∀ i < J, f i < 256)
    (hg : ∀ i < J, g i < 256) :
    Pilot.LinT.dotW J (packed 32 J f) (packed 32 J g) = ∑ a ∈ range J, f a * g (J - 1 - a) := by
  have hfit : ∀ j < J + J, conv J J f g j < 2^32 := by
    intro j hj
    have h1 : conv J J f g j ≤ ∑ k ∈ range (J + J), conv J J f g k :=
      Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    rw [conv_total] at h1
    have h2 : ∑ i ∈ range J, f i ≤ J * 255 := sum_le_mul (fun i hi => by have := hf i hi; omega)
    have h3 : ∑ i ∈ range J, g i ≤ J * 255 := sum_le_mul (fun i hi => by have := hg i hi; omega)
    have h4 := Nat.mul_le_mul h2 h3
    have h5 : J * 255 * (J * 255) ≤ 256 * 255 * (256 * 255) := Nat.mul_le_mul (by omega) (by omega)
    have h6 : (2:ℕ)^32 = 4294967296 := by norm_num
    rw [h6]
    omega
  unfold Pilot.LinT.dotW
  rw [fld_eq, laneE_eq, coefficient_of_product (i := J - 1) f g (by omega) hfit]
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  try simp only [Nat.succ_eq_add_one]
  rw [show J - 1 + 1 = J by omega]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha' := Finset.mem_range.mp ha
  show (if a < J then f a else 0) * (if J - 1 - a < J then g (J - 1 - a) else 0) = f a * g (J - 1 - a)
  rw [if_pos ha', if_pos (show J - 1 - a < J by omega)]
theorem orth_ofK {t : Pilot.NodesL.Tab} (h : Pilot.LinT.orthK t = true) :
    LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val) := by
  unfold Pilot.LinT.orthK at h
  simp only [Bool.and_eq_true, ChainUW.natStrict_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hJ1, hJ2⟩, hrows⟩, hbd⟩, hpairs⟩ := h
  have hk : ∀ x < t.nc, (t.k.getD x []).length = t.J := fun x hx => by
    have r := (allBelow_spec _ _).mp hrows x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at r
    exact r.2
  have hc : ∀ x < t.nc, (t.ch.getD x []).length = t.J := fun x hx => by
    have r := (allBelow_spec _ _).mp hrows x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at r
    exact r.1
  have hb : ∀ x < t.nc, ∀ j < t.J, Pilot.LinT.part 0 (t.kA j x) < 256 ∧ Pilot.LinT.part 1 (t.kA j x) < 256 ∧
      Pilot.LinT.part 0 (t.chA j x) < 256 ∧ Pilot.LinT.part 1 (t.chA j x) < 256 := fun x hx j hj => by
    have r := (allBelow_spec _ _).mp ((allBelow_spec _ _).mp hbd x hx) j hj
    simp only [Bool.and_eq_true, Nat.blt_eq] at r
    exact ⟨r.1.1.1, r.1.1.2, r.1.2, r.2⟩
  have hbK : ∀ p < 2, ∀ x < t.nc, ∀ j < t.J, Pilot.LinT.part p (t.kA j x) < 256 := by
    intro p hp x hx j hj
    interval_cases p
    · exact (hb x hx j hj).1
    · exact (hb x hx j hj).2.1
  have hbC : ∀ p < 2, ∀ x < t.nc, ∀ j < t.J, Pilot.LinT.part p (t.chA j x) < 256 := by
    intro p hp x hx j hj
    interval_cases p
    · exact (hb x hx j hj).2.2.1
    · exact (hb x hx j hj).2.2.2
  intro x0 x hs
  have hd : ∀ p < 2, ∀ q < 2,
      Pilot.LinT.dotW t.J (Pilot.NodesU.fld (32 * t.J) x0.val (Pilot.LinT.matK t p))
        (Pilot.NodesU.fld (32 * t.J) x.val (Pilot.LinT.matC t q)) =
      ∑ a ∈ range t.J, Pilot.LinT.part p (t.kA a x0.val) * Pilot.LinT.part q (t.chA a x.val) := by
    intro p hp q hq
    rw [matK_fld x0.isLt hk (hbK p hp), matC_fld x.isLt hc (hbC q hq),
      dotW_eq hJ1 hJ2 (fun i hi => hbK p hp x0.val x0.isLt i hi)
        (fun i hi => hbC q hq x.val x.isLt (t.J - 1 - i) (by omega))]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha' := Finset.mem_range.mp ha
    rw [show t.J - 1 - (t.J - 1 - a) = a by omega]
  have hr := (allBelow_spec _ _).mp ((allBelow_spec _ _).mp hpairs x0.val x0.isLt) x.val x.isLt
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hr
  have hs' : t.slA x.val = t.slA x0.val := hs
  rcases hr with hr | hr
  · exact absurd hs' hr
  rw [hd 0 (by norm_num) 0 (by norm_num), hd 1 (by norm_num) 1 (by norm_num), hd 0 (by norm_num) 1 (by norm_num),
    hd 1 (by norm_num) 0 (by norm_num)] at hr
  have e : ∑ j ∈ range t.J, t.kA j x0.val * t.chA j x.val =
      ((∑ j ∈ range t.J, (Pilot.LinT.part 0 (t.kA j x0.val) * Pilot.LinT.part 0 (t.chA j x.val) +
        Pilot.LinT.part 1 (t.kA j x0.val) * Pilot.LinT.part 1 (t.chA j x.val)) : ℕ) : ℤ) -
      ((∑ j ∈ range t.J, (Pilot.LinT.part 0 (t.kA j x0.val) * Pilot.LinT.part 1 (t.chA j x.val) +
        Pilot.LinT.part 1 (t.kA j x0.val) * Pilot.LinT.part 0 (t.chA j x.val)) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => mul_parts _ _)
  have hS : ∑ j ∈ range t.J, (Pilot.LinT.part 0 (t.kA j x0.val) * Pilot.LinT.part 0 (t.chA j x.val) +
        Pilot.LinT.part 1 (t.kA j x0.val) * Pilot.LinT.part 1 (t.chA j x.val)) =
      (if x.val = x0.val then t.N else 0) +
      ∑ j ∈ range t.J, (Pilot.LinT.part 0 (t.kA j x0.val) * Pilot.LinT.part 1 (t.chA j x.val) +
        Pilot.LinT.part 1 (t.kA j x0.val) * Pilot.LinT.part 0 (t.chA j x.val)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  show ∑ j ∈ range t.J, t.kA j x0.val * t.chA j x.val = if x = x0 then (t.N : ℤ) else 0
  rw [e, hS, Nat.cast_add, add_sub_cancel_right]
  by_cases hx : x = x0
  · rw [if_pos (congrArg Fin.val hx), if_pos hx]
  · rw [if_neg (fun h' => hx (Fin.ext h')), if_neg hx]
    exact Nat.cast_zero
end CutSound.PagesL1b
end
end
section
noncomputable section
namespace CutSound.PagesSpreadW
open Finset CutSound.Word CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesU1
theorem word_pairs (b : ℕ) (y : ℕ → ℕ) : ∀ B : ℕ,
    word (b*b) B (fun j => y (2*j) + y (2*j+1) * b) = word b (2*B) y
  | 0 => by simp [word]
  | B+1 => by
    have ih := word_pairs b y B
    have e2 : 2 * (B+1) = 2*B + 1 + 1 := by ring
    rw [e2]
    unfold word at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hb : (b*b)^B = b^(2*B) := by rw [← pow_two, ← pow_mul]
    rw [hb]
    ring
def blk (w1 k : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ := packed w1 (2^k) (fun i => f (2^k * j + i))
theorem blk_split (w1 k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w1) (j : ℕ) :
    Nat.mod (blk w1 (k+1) f j) (2^(w1 * 2^k)) = blk w1 k f (2*j) ∧
    blk w1 (k+1) f j >>> (w1 * 2^k) = blk w1 k f (2*j+1) := by
  have e : blk w1 (k+1) f j = packed w1 (2^k + 2^k) (fun i => f (2^k * (2*j) + i)) := by
    show packed w1 (2^(k+1)) (fun i => f (2^(k+1) * j + i)) = _
    have e1 : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; ring
    have e3 : (fun i => f (2^(k+1) * j + i)) = (fun i => f (2^k * (2*j) + i)) := by
      funext i
      congr 1
      rw [pow_succ]
      ring
    rw [e3, e1]
  have hg : Fits w1 (2^k) (fun i => f (2^k * (2*j) + i)) := fun i _ => hf _
  obtain ⟨h1, h2⟩ := split_word w1 (2^k) (2^k) (fun i => f (2^k * (2*j) + i)) hg
  rw [e]
  refine ⟨h1, ?_⟩
  rw [h2]
  apply pack_congr
  intro i _
  show f (2^k * (2*j) + (2^k + i)) = f (2^k * (2*j+1) + i)
  congr 1
  ring
theorem sprStep_blk (w1 w2 d k : ℕ) (h12 : w1 ≤ w2) (hw2 : 0 < w2) (hkd : k < d) (f : ℕ → ℕ)
    (hf : ∀ i, f i < 2^w1) :
    Pilot.NodesU.sprStep w1 w2 d k (packed (w2 * 2^(k+1)) (2^(d-(k+1))) (blk w1 (k+1) f)) =
      packed (w2 * 2^k) (2^(d-k)) (blk w1 k f) := by
  have e2k : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; ring
  have hB : 2^(d-k) = 2 * 2^(d-(k+1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have hs0 : 0 < w2 * 2^(k+1) := Nat.mul_pos hw2 (Nat.two_pow_pos _)
  have has : w1 * 2^k ≤ w2 * 2^(k+1) := by
    rw [e2k]
    have := Nat.mul_le_mul_right (2^k) h12
    rw [Nat.mul_add]
    omega
  have hM : Pilot.ones (w2 * 2^(k+1)) (2^(d-(k+1))) * Pilot.lowMask (w1 * 2^k) =
      packed (w2 * 2^(k+1)) (2^(d-(k+1))) (fun _ => 2^(w1 * 2^k) - 1) := by
    rw [pones, plm, lowMask_eq]
    exact constant_eq _ _ _ hs0
  have hxs : ∀ j, blk w1 (k+1) f j < 2^(w2 * 2^(k+1)) := fun j =>
    lt_of_lt_of_le (packed_lt w1 _ _ (fun i _ => hf _))
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h12))
  have hx : Fits (w2 * 2^(k+1)) (2^(d-(k+1))) (blk w1 (k+1) f) := fun j _ => hxs j
  have hMf : Fits (w2 * 2^(k+1)) (2^(d-(k+1))) (fun _ => 2^(w1 * 2^k) - 1) := fun _ _ => by
    show 2^(w1 * 2^k) - 1 < 2^(w2 * 2^(k+1))
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) has
    have := Nat.two_pow_pos (w1 * 2^k)
    omega
  have hlow : ∀ j, (blk w1 (k+1) f j &&& (2^(w1 * 2^k) - 1)) = blk w1 k f (2*j) := by
    intro j
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact (blk_split w1 k f hf j).1
  have hhigh : ∀ j, blk w1 (k+1) f j - blk w1 k f (2*j) = blk w1 k f (2*j+1) * 2^(w1 * 2^k) := by
    intro j
    have hm : Nat.mod (blk w1 (k+1) f j) (2^(w1 * 2^k)) = blk w1 k f (2*j) := (blk_split w1 k f hf j).1
    have hd : Nat.mod (blk w1 (k+1) f j) (2^(w1 * 2^k)) +
        2^(w1 * 2^k) * (blk w1 (k+1) f j / 2^(w1 * 2^k)) = blk w1 (k+1) f j :=
      Nat.mod_add_div _ _
    have hq : blk w1 (k+1) f j / 2^(w1 * 2^k) = blk w1 k f (2*j+1) := by
      rw [← Nat.shiftRight_eq_div_pow]
      exact (blk_split w1 k f hf j).2
    rw [hm, hq] at hd
    rw [Nat.mul_comm (blk w1 k f (2*j+1))]
    omega
  have hlo : packed (w2 * 2^(k+1)) (2^(d-(k+1))) (blk w1 (k+1) f) &&&
      packed (w2 * 2^(k+1)) (2^(d-(k+1))) (fun _ => 2^(w1 * 2^k) - 1) =
      packed (w2 * 2^(k+1)) (2^(d-(k+1))) (fun j => blk w1 k f (2*j)) := by
    rw [word_and hs0 _ _ hx hMf]
    exact pack_congr _ _ (fun j _ => hlow j)
  have hle : ∀ j < 2^(d-(k+1)), blk w1 k f (2*j) ≤ blk w1 (k+1) f j := fun j _ => by
    rw [← hlow j]
    exact Nat.and_le_left
  have hsub : packed (w2 * 2^(k+1)) (2^(d-(k+1))) (blk w1 (k+1) f) -
      packed (w2 * 2^(k+1)) (2^(d-(k+1))) (fun j => blk w1 k f (2*j)) =
      packed (w2 * 2^(k+1)) (2^(d-(k+1))) (fun j => blk w1 k f (2*j+1) * 2^(w1 * 2^k)) := by
    rw [pack_sub _ _ _ _ hle]
    exact pack_congr _ _ (fun j _ => hhigh j)
  have hpow : ∀ j, blk w1 k f (2*j+1) * 2^(w1 * 2^k) * 2^((w2 - w1) * 2^k) =
      blk w1 k f (2*j+1) * 2^(w2 * 2^k) := by
    intro j
    rw [Nat.mul_assoc, ← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' h12]
  have hs2 : 2^(w2 * 2^(k+1)) = 2^(w2 * 2^k) * 2^(w2 * 2^k) := by
    rw [← pow_add, e2k, Nat.mul_add]
  unfold Pilot.NodesU.sprStep
  simp only [ChainUW.natStrict_eq, Nat.one_shiftLeft]
  rw [hM, hlo, hsub, Nat.shiftLeft_eq, pack_scale, pack_add]
  calc packed (w2 * 2^(k+1)) (2^(d-(k+1)))
        (fun j => blk w1 k f (2*j) + blk w1 k f (2*j+1) * 2^(w1 * 2^k) * 2^((w2 - w1) * 2^k))
      = packed (w2 * 2^(k+1)) (2^(d-(k+1))) (fun j => blk w1 k f (2*j) + blk w1 k f (2*j+1) * 2^(w2 * 2^k)) :=
        pack_congr _ _ (fun j _ => by rw [hpow j])
    _ = packed (w2 * 2^k) (2^(d-k)) (blk w1 k f) := by
        show word (2^(w2 * 2^(k+1))) (2^(d-(k+1))) _ = word (2^(w2 * 2^k)) (2^(d-k)) (blk w1 k f)
        rw [hs2, word_pairs (2^(w2 * 2^k)) (blk w1 k f), hB]
theorem blk_zero (w1 : ℕ) (f : ℕ → ℕ) (j : ℕ) : blk w1 0 f j = f j := by
  simp [blk, packed, word]
theorem sprLev_blk (w1 w2 d : ℕ) (h12 : w1 ≤ w2) (hw2 : 0 < w2) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w1) :
    ∀ j, j ≤ d → Pilot.NodesU.sprLev w1 w2 d j (packed (w2 * 2^j) (2^(d-j)) (blk w1 j f)) = packed w2 (2^d) f
  | 0, _ => by
    rw [Pilot.NodesU.sprLev, pow_zero, Nat.mul_one, Nat.sub_zero]
    exact pack_congr _ _ (fun j _ => blk_zero w1 f j)
  | j+1, hj => by
    rw [Pilot.NodesU.sprLev, sprStep_blk w1 w2 d j h12 hw2 (by omega) f hf]
    exact sprLev_blk w1 w2 d h12 hw2 f hf j (by omega)
theorem spreadW_packed {w1 w2 d : ℕ} (h12 : w1 ≤ w2) (hw2 : 0 < w2) (f : ℕ → ℕ) (hf : Fits w1 (2^d) f) :
    Pilot.NodesU.spreadW w1 w2 d (packed w1 (2^d) f) = packed w2 (2^d) f := by
  have hf' : ∀ i, (fun i => if i < 2^d then f i else 0) i < 2^w1 := by
    intro i
    show (if i < 2^d then f i else 0) < 2^w1
    split
    · next hi => exact hf i hi
    · exact Nat.two_pow_pos _
  have e1 : ∀ w, packed w (2^d) f = packed w (2^d) (fun i => if i < 2^d then f i else 0) := fun w =>
    pack_congr _ _ (fun i hi => by
      show f i = if i < 2^d then f i else 0
      rw [if_pos hi])
  have e3 : packed w1 (2^d) (fun i => if i < 2^d then f i else 0) =
      packed (w2 * 2^d) (2^(d-d)) (blk w1 d (fun i => if i < 2^d then f i else 0)) := by
    rw [Nat.sub_self, pow_zero]
    show _ = ∑ j ∈ range 1, blk w1 d (fun i => if i < 2^d then f i else 0) j * (2^(w2 * 2^d))^j
    rw [Finset.sum_range_one, pow_zero, Nat.mul_one]
    unfold blk
    simp only [Nat.mul_zero, Nat.zero_add]
  unfold Pilot.NodesU.spreadW
  rw [e1 w1, e1 w2, e3]
  exact sprLev_blk w1 w2 d h12 hw2 _ hf' d le_rfl
end CutSound.PagesSpreadW
end
end
section
noncomputable section
namespace CutSound.PagesU2
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesClass CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesSpreadW
theorem fits_mono {w w' n : ℕ} {f : ℕ → ℕ} (h : w ≤ w') (hf : Fits w n f) : Fits w' n f :=
  fun i hi => lt_of_lt_of_le (hf i hi) (Nat.pow_le_pow_right (by norm_num) h)
theorem classW_packed {w n : ℕ} (hw : 0 < w) {tf zf a1f b1f a2f b2f V : ℕ → ℕ}
    (fZ : Fits w n zf) (fA1 : Fits w n a1f) (fB1 : Fits w n b1f) (fA2 : Fits w n a2f) (fB2 : Fits w n b2f)
    (p3 q3 pa qa pb qb pc qc pd qd bp bq : ℕ)
    (hv : ∀ L < n, (tf L : ℤ) + ((p3 : ℤ) - q3) * (zf L : ℤ) + ((pa : ℤ) - qa) * (a1f L : ℤ) +
        ((pb : ℤ) - qb) * (b1f L : ℤ) + ((pc : ℤ) - qc) * (a2f L : ℤ) + ((pd : ℤ) - qd) * (b2f L : ℤ) +
        ((bp : ℤ) - bq) = (V L : ℤ))
    (hV : Fits w n V) :
    Pilot.Nodes.classW w n (Pilot.lowMask (w*n)) (packed w n tf) (packed w n zf) (packed w n a1f)
      (packed w n b1f) (packed w n a2f) (packed w n b2f) p3 q3 pa qa pb qb pc qc pd qd bp bq = packed w n V := by
  have hr := classW_rep w n (packed w n tf) (packed w n zf) (packed w n a1f) (packed w n b1f) (packed w n a2f)
    (packed w n b2f) p3 q3 pa qa pb qb pc qc pd qd bp bq hw (rep_packed w n tf) (rep_packed w n zf)
    (rep_packed w n a1f) (rep_packed w n b1f) (rep_packed w n a2f) (rep_packed w n b2f)
    (packed_le_lm fZ) (packed_le_lm fA1) (packed_le_lm fB1) (packed_le_lm fA2) (packed_le_lm fB2)
  have hr2 := rep_congr hr hv
  have hle : Pilot.Nodes.classW w n (Pilot.lowMask (w*n)) (packed w n tf) (packed w n zf) (packed w n a1f)
      (packed w n b1f) (packed w n a2f) (packed w n b2f) p3 q3 pa qa pb qb pc qc pd qd bp bq ≤
      Pilot.lowMask (w*n) := lm_le _ _
  have hb : ∀ L < n, 0 ≤ (V L : ℤ) ∧ (V L : ℤ) < 2^w := fun L hL =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast hV L hL⟩
  rw [decode_le w n _ _ hb hr2 hle]
  exact pack_congr _ _ (fun L _ => Int.toNat_natCast (V L))
theorem classOf_packed {W n beta : ℕ} (hW : 0 < W) {tf zf a1f b1f a2f b2f : ℕ → ℕ} {G : ℕ → ℕ → ℕ}
    (fZ : Fits W n zf) (fA1 : Fits W n a1f) (fB1 : Fits W n b1f) (fA2 : Fits W n a2f) (fB2 : Fits W n b2f)
    (hrc : ∀ L < n, Pilot.ChainU.recon6 beta (tf L) (zf L) (a1f L) (b1f L) (a2f L) (b2f L) =
      ([G 0 L, G 1 L, G 2 L, G 3 L, G 4 L, G 5 L], true))
    (hG : ∀ s < 6, Fits W n (fun L => 6 * G s L)) {s : ℕ} (hs : s < 6) :
    Pilot.NodesU.classOf W n (Pilot.lowMask (W*n)) beta s (packed W n tf) (packed W n zf) (packed W n a1f)
      (packed W n b1f) (packed W n a2f) (packed W n b2f) = packed W n (fun L => 6 * G s L) := by
  interval_cases s
  · show Pilot.Nodes.classW W n _ _ _ _ _ _ _ 1 0 2 0 0 1 2 0 0 1 0 (3 * beta) = _
    apply classW_packed hW fZ fA1 fB1 fA2 fB2 _ _ _ _ _ _ _ _ _ _ _ _ _ (hG 0 (by norm_num))
    intro L hL
    have e := congrArg (fun x : ℕ => (x : ℤ)) (recon6_inv (hrc L hL)).1
    push_cast at e ⊢
    linear_combination e
  · show Pilot.Nodes.classW W n _ _ _ _ _ _ _ 0 1 1 0 1 0 0 1 2 0 0 (2 * beta) = _
    apply classW_packed hW fZ fA1 fB1 fA2 fB2 _ _ _ _ _ _ _ _ _ _ _ _ _ (hG 1 (by norm_num))
    intro L hL
    have e := congrArg (fun x : ℕ => (x : ℤ)) (recon6_inv (hrc L hL)).2.1
    push_cast at e ⊢
    linear_combination e
  · show Pilot.Nodes.classW W n _ _ _ _ _ _ _ 1 0 0 1 2 0 0 1 0 1 0 0 = _
    apply classW_packed hW fZ fA1 fB1 fA2 fB2 _ _ _ _ _ _ _ _ _ _ _ _ _ (hG 2 (by norm_num))
    intro L hL
    have e := congrArg (fun x : ℕ => (x : ℤ)) (recon6_inv (hrc L hL)).2.2.1
    push_cast at e ⊢
    linear_combination e
  · show Pilot.Nodes.classW W n _ _ _ _ _ _ _ 0 1 0 2 1 0 2 0 0 1 beta 0 = _
    apply classW_packed hW fZ fA1 fB1 fA2 fB2 _ _ _ _ _ _ _ _ _ _ _ _ _ (hG 3 (by norm_num))
    intro L hL
    have e := congrArg (fun x : ℕ => (x : ℤ)) (recon6_inv (hrc L hL)).2.2.2.1
    push_cast at e ⊢
    linear_combination e
  · show Pilot.Nodes.classW W n _ _ _ _ _ _ _ 1 0 0 1 0 1 0 1 2 0 0 0 = _
    apply classW_packed hW fZ fA1 fB1 fA2 fB2 _ _ _ _ _ _ _ _ _ _ _ _ _ (hG 4 (by norm_num))
    intro L hL
    have e := congrArg (fun x : ℕ => (x : ℤ)) (recon6_inv (hrc L hL)).2.2.2.2.1
    push_cast at e ⊢
    linear_combination e
  · show Pilot.Nodes.classW W n _ _ _ _ _ _ _ 0 1 1 0 0 2 0 1 0 1 (4 * beta) 0 = _
    apply classW_packed hW fZ fA1 fB1 fA2 fB2 _ _ _ _ _ _ _ _ _ _ _ _ _ (hG 5 (by norm_num))
    intro L hL
    have e := congrArg (fun x : ℕ => (x : ℤ)) (recon6_inv (hrc L hL)).2.2.2.2.2
    push_cast at e ⊢
    linear_combination e
theorem orderWins_eq {TW w h nW gb Xt Xz Xa Xb i : ℕ} (hTW : TW ≤ 96) (hw : 0 < w) (hw96 : w ≤ 96)
    {tf zf a1f b1f a2f b2f : ℕ → ℕ} {G : ℕ → ℕ → ℕ}
    (fT : Fits TW (2^h) tf) (fZ : Fits w (2^h) zf) (fA1 : Fits w (2^h) a1f) (fB1 : Fits w (2^h) b1f)
    (fA2 : Fits w (2^h) a2f) (fB2 : Fits w (2^h) b2f)
    (hT : Pilot.NodesU.cut TW gb (2^h) (Pilot.NodesU.fld (TW * nW + 256) i Xt) = packed TW (2^h) tf)
    (hZ : Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) i Xz) = packed w (2^h) zf)
    (hA1 : Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) (2 * i) Xa) = packed w (2^h) a1f)
    (hB1 : Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) (2 * i + 1) Xa) = packed w (2^h) b1f)
    (hA2 : Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) (2 * i) Xb) = packed w (2^h) a2f)
    (hB2 : Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) (2 * i + 1) Xb) = packed w (2^h) b2f)
    (hrc : ∀ L < 2^h, Pilot.ChainU.recon6 (2^(w-1)) (tf L) (zf L) (a1f L) (b1f L) (a2f L) (b2f L) =
      ([G 0 L, G 1 L, G 2 L, G 3 L, G 4 L, G 5 L], true))
    (hG : ∀ s < 6, Fits 96 (2^h) (fun L => 6 * G s L)) :
    Pilot.NodesU.orderWins TW w h nW gb Xt Xz Xa Xb i =
      [packed 96 (2^h) (fun L => 6 * G 0 L), packed 96 (2^h) (fun L => 6 * G 1 L),
       packed 96 (2^h) (fun L => 6 * G 2 L), packed 96 (2^h) (fun L => 6 * G 3 L),
       packed 96 (2^h) (fun L => 6 * G 4 L), packed 96 (2^h) (fun L => 6 * G 5 L)] := by
  have h96 : (0:ℕ) < 96 := by norm_num
  unfold Pilot.NodesU.orderWins
  simp only [ChainUW.natStrict_eq, Nat.one_shiftLeft]
  rw [hT, hZ, hA1, hB1, hA2, hB2, spreadW_packed hTW h96 tf fT, spreadW_packed hw96 h96 zf fZ,
    spreadW_packed hw96 h96 a1f fA1, spreadW_packed hw96 h96 b1f fB1, spreadW_packed hw96 h96 a2f fA2,
    spreadW_packed hw96 h96 b2f fB2]
  have hc : ∀ s < 6, Pilot.NodesU.classOf 96 (2^h) (Pilot.lowMask (96 * 2^h)) (2^(w-1)) s (packed 96 (2^h) tf)
      (packed 96 (2^h) zf) (packed 96 (2^h) a1f) (packed 96 (2^h) b1f) (packed 96 (2^h) a2f)
      (packed 96 (2^h) b2f) = packed 96 (2^h) (fun L => 6 * G s L) := fun s hs =>
    classOf_packed h96 (fits_mono hw96 fZ) (fits_mono hw96 fA1) (fits_mono hw96 fB1) (fits_mono hw96 fA2)
      (fits_mono hw96 fB2) hrc hG hs
  rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num), hc 4 (by norm_num),
    hc 5 (by norm_num)]
theorem fld_rows {wd : ℕ} (F : ℕ → ℕ → ℕ) (hF : ∀ a < 6, ∀ b < 6, F a b < 2^wd) {i s : ℕ} (hi : i < 6)
    (hs : s < 6) :
    Pilot.NodesU.fld wd (6 * i + s) (Pilot.NodesU.catW wd
      ([F 0 0, F 0 1, F 0 2, F 0 3, F 0 4, F 0 5] ++ [F 1 0, F 1 1, F 1 2, F 1 3, F 1 4, F 1 5] ++
       [F 2 0, F 2 1, F 2 2, F 2 3, F 2 4, F 2 5] ++ [F 3 0, F 3 1, F 3 2, F 3 3, F 3 4, F 3 5] ++
       [F 4 0, F 4 1, F 4 2, F 4 3, F 4 4, F 4 5] ++ [F 5 0, F 5 1, F 5 2, F 5 3, F 5 4, F 5 5])) = F i s := by
  rw [fld_catW]
  · interval_cases i <;> interval_cases s <;> rfl
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hF _ (by norm_num) _ (by norm_num)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
theorem classWins_fld {TW w h nW gb Xt Xz Xa Xb : ℕ} {G : ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ i < 6, Pilot.NodesU.orderWins TW w h nW gb Xt Xz Xa Xb i =
      [packed 96 (2^h) (fun L => 6 * G i 0 L), packed 96 (2^h) (fun L => 6 * G i 1 L),
       packed 96 (2^h) (fun L => 6 * G i 2 L), packed 96 (2^h) (fun L => 6 * G i 3 L),
       packed 96 (2^h) (fun L => 6 * G i 4 L), packed 96 (2^h) (fun L => 6 * G i 5 L)])
    (hG : ∀ i < 6, ∀ s < 6, Fits 96 (2^h) (fun L => 6 * G i s L)) {i s : ℕ} (hi : i < 6) (hs : s < 6) :
    Pilot.NodesU.fld (96 * 2^h) (6 * i + s) (Pilot.NodesU.classWins TW w h nW gb Xt Xz Xa Xb) =
      packed 96 (2^h) (fun L => 6 * G i s L) := by
  unfold Pilot.NodesU.classWins
  simp only [Nat.one_shiftLeft]
  rw [hO 0 (by norm_num), hO 1 (by norm_num), hO 2 (by norm_num), hO 3 (by norm_num), hO 4 (by norm_num),
    hO 5 (by norm_num)]
  exact fld_rows (fun a b => packed 96 (2^h) (fun L => 6 * G a b L))
    (fun a ha b hb => packed_lt 96 (2^h) _ (hG a ha b hb)) hi hs
end CutSound.PagesU2
end
end
section
noncomputable section
namespace CutSound.PagesU3
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesU1 CutSound.PagesU1b
theorem recT_lt {TW nW : ℕ} (hTW : 0 < TW) (h128 : TW ≤ 128) (c T : ℕ) :
    Pilot.NodesU.recT TW nW c T < 2^(TW * nW + 256) := by
  unfold Pilot.NodesU.recT
  exact add_shl_lt (cut_lt _ _ _ _) (foldPair_lt _ _ hTW h128)
theorem catW3_lt {a b c : ℕ} (ha : a < 2^256) (hb : b < 2^256) (hc : c < 2^256) :
    Pilot.NodesU.catW 256 [a, b, c] < 2^768 := by
  rw [catW_packed]
  have h := packed_lt 256 [a, b, c].length (fun i => [a, b, c].getD i 0) (by
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact ha
    · exact hb
    · exact hc)
  simpa using h
theorem recC_lt {w nW : ℕ} (hw : 0 < w) (h42 : 3 * w ≤ 128) (c m V : ℕ) :
    Pilot.NodesU.recC w nW c m V < 2^(w * nW + 768) := by
  unfold Pilot.NodesU.recC
  simp only [ChainUW.natStrict_eq]
  exact add_shl_lt (cut_lt _ _ _ _)
    (catW3_lt (foldPair_lt _ _ (by omega) h42) (foldPair_lt _ _ (by omega) h42) (foldPair_lt _ _ (by omega) h42))
theorem recTs_lt {TW nW : ℕ} (hTW : 0 < TW) (h128 : TW ≤ 128) :
    ∀ (cs Ts : List ℕ), ∀ x ∈ Pilot.NodesU.recTs TW nW cs Ts, x < 2^(TW * nW + 256)
  | [], _, x, hx => by simp [Pilot.NodesU.recTs] at hx
  | _ :: _, [], x, hx => by simp [Pilot.NodesU.recTs] at hx
  | c :: cs, T :: Ts, x, hx => by
    simp only [Pilot.NodesU.recTs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact recT_lt hTW h128 c T
    · exact recTs_lt hTW h128 cs Ts x hx
theorem recTs_length (TW nW : ℕ) : ∀ (cs Ts : List ℕ),
    (Pilot.NodesU.recTs TW nW cs Ts).length = min cs.length Ts.length
  | [], _ => by simp [Pilot.NodesU.recTs]
  | _ :: _, [] => by simp [Pilot.NodesU.recTs]
  | c :: cs, T :: Ts => by
    simp only [Pilot.NodesU.recTs, List.length_cons, recTs_length TW nW cs Ts]
    omega
theorem recTs_getD (TW nW : ℕ) : ∀ (cs Ts : List ℕ) (i : ℕ), i < cs.length → i < Ts.length →
    (Pilot.NodesU.recTs TW nW cs Ts).getD i 0 = Pilot.NodesU.recT TW nW (cs.getD i 0) (Ts.getD i 0)
  | [], _, i, h, _ => by simp at h
  | _ :: _, [], i, _, h => by simp at h
  | c :: cs, T :: Ts, 0, _, _ => by
    simp only [Pilot.NodesU.recTs, List.getD_cons_zero]
  | c :: cs, T :: Ts, i+1, h1, h2 => by
    simp only [Pilot.NodesU.recTs, List.getD_cons_succ]
    simp only [List.length_cons] at h1 h2
    exact recTs_getD TW nW cs Ts i (by omega) (by omega)
theorem extT_fld {TW nW : ℕ} (hTW : 0 < TW) (h128 : TW ≤ 128) {cs Ts : List ℕ} {i : ℕ} (h1 : i < cs.length)
    (h2 : i < Ts.length) :
    Pilot.NodesU.fld (TW * nW + 256) i (Pilot.NodesU.extT TW nW cs Ts) =
      Pilot.NodesU.recT TW nW (cs.getD i 0) (Ts.getD i 0) := by
  unfold Pilot.NodesU.extT
  have hl : i < (Pilot.NodesU.recTs TW nW cs Ts).length := by
    rw [recTs_length]
    omega
  rw [fld_catW (recTs_lt hTW h128 cs Ts) hl, recTs_getD TW nW cs Ts i h1 h2]
theorem recCs_lt {w nW : ℕ} (hw : 0 < w) (h42 : 3 * w ≤ 128) :
    ∀ (cs ms Vs : List ℕ), ∀ x ∈ Pilot.NodesU.recCs w nW cs ms Vs, x < 2^(w * nW + 768)
  | [], _, _, x, hx => by simp [Pilot.NodesU.recCs] at hx
  | _ :: _, [], _, x, hx => by simp [Pilot.NodesU.recCs] at hx
  | _ :: _, _ :: _, [], x, hx => by simp [Pilot.NodesU.recCs] at hx
  | c :: cs, m :: ms, V :: Vs, x, hx => by
    simp only [Pilot.NodesU.recCs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact recC_lt hw h42 c m V
    · exact recCs_lt hw h42 cs ms Vs x hx
theorem recCs_length (w nW : ℕ) : ∀ (cs ms Vs : List ℕ),
    (Pilot.NodesU.recCs w nW cs ms Vs).length = min cs.length (min ms.length Vs.length)
  | [], _, _ => by simp [Pilot.NodesU.recCs]
  | _ :: _, [], _ => by simp [Pilot.NodesU.recCs]
  | _ :: _, _ :: _, [] => by simp [Pilot.NodesU.recCs]
  | c :: cs, m :: ms, V :: Vs => by
    simp only [Pilot.NodesU.recCs, List.length_cons, recCs_length w nW cs ms Vs]
    omega
theorem recCs_getD (w nW : ℕ) : ∀ (cs ms Vs : List ℕ) (i : ℕ), i < cs.length → i < ms.length → i < Vs.length →
    (Pilot.NodesU.recCs w nW cs ms Vs).getD i 0 =
      Pilot.NodesU.recC w nW (cs.getD i 0) (ms.getD i 0) (Vs.getD i 0)
  | [], _, _, i, h, _, _ => by simp at h
  | _ :: _, [], _, i, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], i, _, _, h => by simp at h
  | c :: cs, m :: ms, V :: Vs, 0, _, _, _ => by
    simp only [Pilot.NodesU.recCs, List.getD_cons_zero]
  | c :: cs, m :: ms, V :: Vs, i+1, h1, h2, h3 => by
    simp only [Pilot.NodesU.recCs, List.getD_cons_succ]
    simp only [List.length_cons] at h1 h2 h3
    exact recCs_getD w nW cs ms Vs i (by omega) (by omega) (by omega)
theorem extC_fld {w nW : ℕ} (hw : 0 < w) (h42 : 3 * w ≤ 128) {cs ms Vs : List ℕ} {i : ℕ} (h1 : i < cs.length)
    (h2 : i < ms.length) (h3 : i < Vs.length) :
    Pilot.NodesU.fld (w * nW + 768) i (Pilot.NodesU.extC w nW cs ms Vs) =
      Pilot.NodesU.recC w nW (cs.getD i 0) (ms.getD i 0) (Vs.getD i 0) := by
  unfold Pilot.NodesU.extC
  have hl : i < (Pilot.NodesU.recCs w nW cs ms Vs).length := by
    rw [recCs_length]
    omega
  rw [fld_catW (recCs_lt hw h42 cs ms Vs) hl, recCs_getD w nW cs ms Vs i h1 h2 h3]
theorem recT_cut {TW nW c m gb n : ℕ} {tf : ℕ → ℕ} (hf : Fits TW m tf) (hc : c + nW ≤ m) (hg : gb + n ≤ nW) :
    Pilot.NodesU.cut TW gb n (Pilot.NodesU.recT TW nW c (packed TW m tf)) = packed TW n (fun L => tf (c + (gb + L))) := by
  unfold Pilot.NodesU.recT
  rw [cut_add_shl _ _ hg, cut_cut_packed hf hc hg]
theorem recC_cut {w nW c m gb n V : ℕ} {bf : ℕ → ℕ} (hdec : Pilot.ChainU.decodeB w m V = packed w m bf)
    (hf : Fits w m bf) (hc : c + nW ≤ m) (hg : gb + n ≤ nW) :
    Pilot.NodesU.cut w gb n (Pilot.NodesU.recC w nW c m V) = packed w n (fun L => bf (c + (gb + L))) := by
  unfold Pilot.NodesU.recC
  simp only [ChainUW.natStrict_eq]
  rw [hdec, cut_add_shl _ _ hg, cut_cut_packed hf hc hg]
theorem low_packed {w m c : ℕ} {f : ℕ → ℕ} (hf : Fits w m f) (hc : c ≤ m) :
    packed w m f &&& Pilot.lowMask (w * c) = packed w c f := by
  have e : packed w m f = packed w (c + (m - c)) f := by rw [Nat.add_sub_cancel' hc]
  rw [e]
  exact mask_packed w c (m - c) f (fun i hi => hf i (by omega))
theorem recT_low {TW nW c m : ℕ} (hTW : 0 < TW) {tf : ℕ → ℕ} (hf : Fits TW m tf) (hc : c ≤ m)
    (h0 : ∑ L ∈ range c, tf L < 2^TW - 1) (h1 : ∑ L ∈ range c, L * tf L < 2^TW - 1) :
    Pilot.NodesU.recT TW nW c (packed TW m tf) >>> (TW * nW) =
      ∑ L ∈ range c, tf L + ((∑ L ∈ range c, L * tf L) <<< 128) := by
  unfold Pilot.NodesU.recT
  rw [shr_add_shl (cut_lt _ _ _ _), low_packed hf hc]
  exact foldPair_packed hTW tf h0 h1
def PS (c p : ℕ) (g : ℕ → ℕ) : ℕ := ∑ t ∈ range ((c + 2) / 3), (if 3 * t + p < c then g (3 * t + p) else 0)
def PM (c p : ℕ) (g : ℕ → ℕ) : ℕ := ∑ t ∈ range ((c + 2) / 3), t * (if 3 * t + p < c then g (3 * t + p) else 0)
theorem recC_low {w nW c m V : ℕ} (hw : 0 < w) {bf : ℕ → ℕ} (hdec : Pilot.ChainU.decodeB w m V = packed w m bf)
    (hf : Fits w m bf) (hc : c ≤ m)
    (h0 : ∀ p < 3, PS c p bf < 2^(3*w) - 1) (h1 : ∀ p < 3, PM c p bf < 2^(3*w) - 1) :
    Pilot.NodesU.recC w nW c m V >>> (w * nW) =
      Pilot.NodesU.catW 256 [PS c 0 bf + (PM c 0 bf <<< 128), PS c 1 bf + (PM c 1 bf <<< 128),
        PS c 2 bf + (PM c 2 bf <<< 128)] := by
  have hw3 : 0 < 3 * w := by omega
  have hfc : Fits w c bf := fun i hi => hf i (by omega)
  unfold Pilot.NodesU.recC
  simp only [ChainUW.natStrict_eq]
  rw [hdec, shr_add_shl (cut_lt _ _ _ _), low_packed hf hc, phase_packed hw bf hfc, phase_packed hw bf hfc,
    phase_packed hw bf hfc, foldPair_packed hw3 _ (h0 0 (by norm_num)) (h1 0 (by norm_num)),
    foldPair_packed hw3 _ (h0 1 (by norm_num)) (h1 1 (by norm_num)),
    foldPair_packed hw3 _ (h0 2 (by norm_num)) (h1 2 (by norm_num))]
  rfl
end CutSound.PagesU3
end
end
section
noncomputable section
namespace CutSound.PagesU4
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesU3
theorem pair_fld0 {W a b : ℕ} (ha : a < 2^W) : Pilot.NodesU.fld W 0 (a + (b <<< W)) = a := by
  rw [fld_eq]
  unfold laneE
  rw [Nat.mul_zero, Nat.shiftRight_zero, and_lowMask, Nat.shiftLeft_eq, lmod_add_mul_right, lmod_of_lt ha]
theorem pair_fld1 {W a b : ℕ} (ha : a < 2^W) (hb : b < 2^W) : Pilot.NodesU.fld W 1 (a + (b <<< W)) = b := by
  rw [fld_eq]
  unfold laneE
  rw [Nat.mul_one, shr_add_shl ha, and_lowMask, lmod_of_lt hb]
theorem sum3 (H : ℕ → ℕ) : ∀ M : ℕ,
    ∑ t ∈ range M, (H (3*t) + H (3*t+1) + H (3*t+2)) = ∑ L ∈ range (3*M), H L
  | 0 => by simp
  | M+1 => by
    rw [Finset.sum_range_succ (fun t => H (3*t) + H (3*t+1) + H (3*t+2)) M, sum3 H M,
      show 3 * (M+1) = 3*M + 3 by ring, Finset.sum_range_add]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero]
    all_goals ring
theorem sum_ite_lt (z : ℕ → ℕ) {c A : ℕ} (h : c ≤ A) :
    ∑ L ∈ range A, (if L < c then z L else 0) = ∑ L ∈ range c, z L := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have h1 : ∑ L ∈ range c, (if L < c then z L else 0) = ∑ L ∈ range c, z L :=
    Finset.sum_congr rfl (fun L hL => if_pos (Finset.mem_range.mp hL))
  have h2 : ∑ j ∈ range e, (if c + j < c then z (c + j) else 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => if_neg (by omega))
  rw [h1, h2, Nat.add_zero]
theorem PS_sum (c : ℕ) (z : ℕ → ℕ) : PS c 0 z + PS c 1 z + PS c 2 z = ∑ L ∈ range c, z L := by
  have h := sum3 (fun L => if L < c then z L else 0) ((c + 2) / 3)
  rw [sum_ite_lt z (A := 3 * ((c + 2) / 3)) (by omega)] at h
  unfold PS
  simp only [Nat.add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact h
theorem PM_sum (c : ℕ) (z : ℕ → ℕ) :
    3 * (PM c 0 z + PM c 1 z + PM c 2 z) + PS c 1 z + 2 * PS c 2 z = ∑ L ∈ range c, L * z L := by
  have h := sum3 (fun L => L * (if L < c then z L else 0)) ((c + 2) / 3)
  have e : ∀ L, L * (if L < c then z L else 0) = (if L < c then L * z L else 0) := fun L => by
    split <;> simp
  simp only [e] at h
  rw [sum_ite_lt (fun L => L * z L) (A := 3 * ((c + 2) / 3)) (by omega)] at h
  rw [← h]
  unfold PM PS
  simp only [Nat.add_zero]
  have key : ∀ t, (if 3 * t < c then 3 * t * z (3 * t) else 0) + (if 3 * t + 1 < c then (3 * t + 1) * z (3 * t + 1) else 0) +
      (if 3 * t + 2 < c then (3 * t + 2) * z (3 * t + 2) else 0) =
      3 * (t * (if 3 * t < c then z (3 * t) else 0)) + 3 * (t * (if 3 * t + 1 < c then z (3 * t + 1) else 0)) +
      3 * (t * (if 3 * t + 2 < c then z (3 * t + 2) else 0)) + (if 3 * t + 1 < c then z (3 * t + 1) else 0) +
      2 * (if 3 * t + 2 < c then z (3 * t + 2) else 0) := by
    intro t
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun t _ => key t)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
theorem rowPN_lane {beta x0n d3 a1 b1 a2 b2 : ℕ} (g : ℕ → ℕ)
    (h : Pilot.ChainU.recon6 beta x0n d3 a1 b1 a2 b2 = ([g 0, g 1, g 2, g 3, g 4, g 5], true)) {s : ℕ}
    (hs : s < 6) :
    x0n + Pilot.NodesU.rowP s d3 a1 b1 a2 b2 beta = Pilot.NodesU.rowN s d3 a1 b1 a2 b2 beta + 6 * g s := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := recon6_inv h
  interval_cases s
  · show x0n + (d3 + 2 * a1 + 2 * a2) = b1 + b2 + 3 * beta + 6 * g 0
    omega
  · show x0n + (a1 + b1 + 2 * b2) = d3 + a2 + 2 * beta + 6 * g 1
    omega
  · show x0n + (d3 + 2 * b1) = a1 + a2 + b2 + 6 * g 2
    omega
  · show x0n + (b1 + 2 * a2 + beta) = d3 + 2 * a1 + b2 + 6 * g 3
    omega
  · show x0n + (d3 + 2 * b2) = a1 + b1 + a2 + 6 * g 4
    omega
  · show x0n + (a1 + 4 * beta) = d3 + 2 * b1 + a2 + b2 + 6 * g 5
    omega
theorem rowP0 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowP 0 x3 a1 b1 a2 b2 bi = x3 + 2 * a1 + 2 * a2 := rfl
theorem rowP1 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowP 1 x3 a1 b1 a2 b2 bi = a1 + b1 + 2 * b2 := rfl
theorem rowP2 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowP 2 x3 a1 b1 a2 b2 bi = x3 + 2 * b1 := rfl
theorem rowP3 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowP 3 x3 a1 b1 a2 b2 bi = b1 + 2 * a2 + bi := rfl
theorem rowP4 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowP 4 x3 a1 b1 a2 b2 bi = x3 + 2 * b2 := rfl
theorem rowP5 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowP 5 x3 a1 b1 a2 b2 bi = a1 + 4 * bi := rfl
theorem rowN0 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowN 0 x3 a1 b1 a2 b2 bi = b1 + b2 + 3 * bi := rfl
theorem rowN1 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowN 1 x3 a1 b1 a2 b2 bi = x3 + a2 + 2 * bi := rfl
theorem rowN2 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowN 2 x3 a1 b1 a2 b2 bi = a1 + a2 + b2 := rfl
theorem rowN3 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowN 3 x3 a1 b1 a2 b2 bi = x3 + 2 * a1 + b2 := rfl
theorem rowN4 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowN 4 x3 a1 b1 a2 b2 bi = a1 + b1 + a2 := rfl
theorem rowN5 (x3 a1 b1 a2 b2 bi : ℕ) : Pilot.NodesU.rowN 5 x3 a1 b1 a2 b2 bi = x3 + 2 * b1 + a2 + b2 := rfl
theorem rowP_sum (S : Finset ℕ) (x3 a1 b1 a2 b2 bi : ℕ → ℕ) {s : ℕ} (hs : s < 6) :
    ∑ L ∈ S, Pilot.NodesU.rowP s (x3 L) (a1 L) (b1 L) (a2 L) (b2 L) (bi L) =
      Pilot.NodesU.rowP s (∑ L ∈ S, x3 L) (∑ L ∈ S, a1 L) (∑ L ∈ S, b1 L) (∑ L ∈ S, a2 L) (∑ L ∈ S, b2 L)
        (∑ L ∈ S, bi L) := by
  interval_cases s <;> simp only [rowP0, rowP1, rowP2, rowP3, rowP4, rowP5, Finset.sum_add_distrib, ← Finset.mul_sum]
theorem rowN_sum (S : Finset ℕ) (x3 a1 b1 a2 b2 bi : ℕ → ℕ) {s : ℕ} (hs : s < 6) :
    ∑ L ∈ S, Pilot.NodesU.rowN s (x3 L) (a1 L) (b1 L) (a2 L) (b2 L) (bi L) =
      Pilot.NodesU.rowN s (∑ L ∈ S, x3 L) (∑ L ∈ S, a1 L) (∑ L ∈ S, b1 L) (∑ L ∈ S, a2 L) (∑ L ∈ S, b2 L)
        (∑ L ∈ S, bi L) := by
  interval_cases s <;> simp only [rowN0, rowN1, rowN2, rowN3, rowN4, rowN5, Finset.sum_add_distrib, ← Finset.mul_sum]
theorem rowP_mul (q x3 a1 b1 a2 b2 bi : ℕ) {s : ℕ} (hs : s < 6) :
    q * Pilot.NodesU.rowP s x3 a1 b1 a2 b2 bi = Pilot.NodesU.rowP s (q * x3) (q * a1) (q * b1) (q * a2) (q * b2) (q * bi) := by
  interval_cases s <;> simp only [rowP0, rowP1, rowP2, rowP3, rowP4, rowP5] <;> ring
theorem rowN_mul (q x3 a1 b1 a2 b2 bi : ℕ) {s : ℕ} (hs : s < 6) :
    q * Pilot.NodesU.rowN s x3 a1 b1 a2 b2 bi = Pilot.NodesU.rowN s (q * x3) (q * a1) (q * b1) (q * a2) (q * b2) (q * bi) := by
  interval_cases s <;> simp only [rowN0, rowN1, rowN2, rowN3, rowN4, rowN5] <;> ring
def recT0 (c : ℕ) (f : ℕ → ℕ) : ℕ := ∑ L ∈ range c, f L + ((∑ L ∈ range c, L * f L) <<< 128)
def recF (c : ℕ) (f : ℕ → ℕ) : ℕ :=
  Pilot.NodesU.catW 256 [PS c 0 f + (PM c 0 f <<< 128), PS c 1 f + (PM c 1 f <<< 128), PS c 2 f + (PM c 2 f <<< 128)]
def PB (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ p < 3, PS c p f < 2^128 ∧ PM c p f < 2^128
theorem recF_fld {c : ℕ} {f : ℕ → ℕ} (hb : PB c f) {p : ℕ} (hp : p < 3) :
    Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 p (recF c f)) = PS c p f ∧
    Pilot.NodesU.fld 128 1 (Pilot.NodesU.fld 256 p (recF c f)) = PM c p f := by
  have hl : ∀ q < 3, PS c q f + (PM c q f <<< 128) < 2^256 := fun q hq =>
    calc _ < 2^(128 + 128) := add_shl_lt (hb q hq).1 (hb q hq).2
      _ = 2^256 := by norm_num
  have hx : ∀ x ∈ [PS c 0 f + (PM c 0 f <<< 128), PS c 1 f + (PM c 1 f <<< 128), PS c 2 f + (PM c 2 f <<< 128)],
      x < 2^256 :=
    List.forall_mem_cons.mpr ⟨hl 0 (by norm_num), List.forall_mem_cons.mpr ⟨hl 1 (by norm_num),
      List.forall_mem_cons.mpr ⟨hl 2 (by norm_num), fun x hx => by simp at hx⟩⟩⟩
  have hf : Pilot.NodesU.fld 256 p (recF c f) = PS c p f + (PM c p f <<< 128) := by
    unfold recF
    rw [fld_catW hx (by simp only [List.length_cons, List.length_nil]; omega)]
    interval_cases p <;> rfl
  rw [hf]
  exact ⟨pair_fld0 (hb p hp).1, pair_fld1 (hb p hp).1 (hb p hp).2⟩
theorem m0_recF {c : ℕ} {f : ℕ → ℕ} (hb : PB c f) :
    Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 0 (recF c f)) +
      Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 1 (recF c f)) +
      Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 2 (recF c f)) = ∑ L ∈ range c, f L := by
  rw [(recF_fld hb (p := 0) (by norm_num)).1, (recF_fld hb (p := 1) (by norm_num)).1,
    (recF_fld hb (p := 2) (by norm_num)).1]
  exact PS_sum c f
theorem mL_recF {c : ℕ} {f : ℕ → ℕ} (hb : PB c f) :
    3 * (Pilot.NodesU.fld 128 1 (Pilot.NodesU.fld 256 0 (recF c f)) +
      Pilot.NodesU.fld 128 1 (Pilot.NodesU.fld 256 1 (recF c f)) +
      Pilot.NodesU.fld 128 1 (Pilot.NodesU.fld 256 2 (recF c f))) +
      Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 1 (recF c f)) +
      2 * Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 2 (recF c f)) = ∑ L ∈ range c, L * f L := by
  rw [(recF_fld hb (p := 0) (by norm_num)).2, (recF_fld hb (p := 1) (by norm_num)).2,
    (recF_fld hb (p := 2) (by norm_num)).2, (recF_fld hb (p := 1) (by norm_num)).1,
    (recF_fld hb (p := 2) (by norm_num)).1]
  exact PM_sum c f
theorem stField_eq {c bs beta : ℕ} {tf zf a1f b1f a2f b2f : ℕ → ℕ} {G : ℕ → ℕ → ℕ} {s : ℕ} (hs : s < 6)
    (hrc : ∀ L < c, Pilot.ChainU.recon6 beta (tf L) (zf L) (a1f L) (b1f L) (a2f L) (b2f L) =
      ([G 0 L, G 1 L, G 2 L, G 3 L, G 4 L, G 5 L], true))
    (hT0 : ∑ L ∈ range c, tf L < 2^128) (hT1 : ∑ L ∈ range c, L * tf L < 2^128)
    (bZ : PB c zf) (bA1 : PB c a1f) (bB1 : PB c b1f) (bA2 : PB c a2f) (bB2 : PB c b2f) :
    Pilot.NodesU.stField c bs beta (recT0 c tf) (recF c zf) (recF c a1f) (recF c b1f) (recF c a2f) (recF c b2f) s =
      ∑ L ∈ range c, 6 * G s L +
        ((bs * ∑ L ∈ range c, 6 * G s L + ∑ L ∈ range c, L * (6 * G s L)) <<< 128) := by
  have lane : ∀ L ∈ range c, tf L + Pilot.NodesU.rowP s (zf L) (a1f L) (b1f L) (a2f L) (b2f L) beta =
      Pilot.NodesU.rowN s (zf L) (a1f L) (b1f L) (a2f L) (b2f L) beta + 6 * G s L :=
    fun L hL => rowPN_lane (fun q => G q L) (hrc L (Finset.mem_range.mp hL)) hs
  have hsum := Finset.sum_congr rfl lane
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    rowP_sum (range c) zf a1f b1f a2f b2f (fun _ => beta) hs,
    rowN_sum (range c) zf a1f b1f a2f b2f (fun _ => beta) hs] at hsum
  have hbc : ∑ L ∈ range c, beta = beta * c := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm c beta]
  rw [hbc] at hsum
  have laneM : ∀ L ∈ range c, L * tf L + Pilot.NodesU.rowP s (L * zf L) (L * a1f L) (L * b1f L) (L * a2f L)
      (L * b2f L) (L * beta) =
      Pilot.NodesU.rowN s (L * zf L) (L * a1f L) (L * b1f L) (L * a2f L) (L * b2f L) (L * beta) +
        L * (6 * G s L) := by
    intro L hL
    have h := congrArg (fun x => L * x) (lane L hL)
    simp only [Nat.mul_add, rowP_mul L _ _ _ _ _ _ hs, rowN_mul L _ _ _ _ _ _ hs] at h
    exact h
  have hsumM := Finset.sum_congr rfl laneM
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    rowP_sum (range c) (fun L => L * zf L) (fun L => L * a1f L) (fun L => L * b1f L) (fun L => L * a2f L)
      (fun L => L * b2f L) (fun L => L * beta) hs,
    rowN_sum (range c) (fun L => L * zf L) (fun L => L * a1f L) (fun L => L * b1f L) (fun L => L * a2f L)
      (fun L => L * b2f L) (fun L => L * beta) hs] at hsumM
  have hbm : ∑ L ∈ range c, L * beta = beta * (c * (c - 1) / 2) := by
    rw [← Finset.sum_mul, Finset.sum_range_id, Nat.mul_comm (c * (c - 1) / 2) beta]
  rw [hbm] at hsumM
  have hA : ∑ L ∈ range c, tf L +
      Pilot.NodesU.rowP s (∑ L ∈ range c, zf L) (∑ L ∈ range c, a1f L) (∑ L ∈ range c, b1f L)
        (∑ L ∈ range c, a2f L) (∑ L ∈ range c, b2f L) (beta * c) -
      Pilot.NodesU.rowN s (∑ L ∈ range c, zf L) (∑ L ∈ range c, a1f L) (∑ L ∈ range c, b1f L)
        (∑ L ∈ range c, a2f L) (∑ L ∈ range c, b2f L) (beta * c) = ∑ L ∈ range c, 6 * G s L := by
    omega
  have hB : ∑ L ∈ range c, L * tf L +
      Pilot.NodesU.rowP s (∑ L ∈ range c, L * zf L) (∑ L ∈ range c, L * a1f L) (∑ L ∈ range c, L * b1f L)
        (∑ L ∈ range c, L * a2f L) (∑ L ∈ range c, L * b2f L) (beta * (c * (c - 1) / 2)) -
      Pilot.NodesU.rowN s (∑ L ∈ range c, L * zf L) (∑ L ∈ range c, L * a1f L) (∑ L ∈ range c, L * b1f L)
        (∑ L ∈ range c, L * a2f L) (∑ L ∈ range c, L * b2f L) (beta * (c * (c - 1) / 2)) =
      ∑ L ∈ range c, L * (6 * G s L) := by
    omega
  unfold Pilot.NodesU.stField recT0
  simp only [ChainUW.natStrict_eq]
  rw [pair_fld0 hT0, pair_fld1 hT0 hT1, m0_recF bZ, m0_recF bA1, m0_recF bB1, m0_recF bA2, m0_recF bB2,
    mL_recF bZ, mL_recF bA1, mL_recF bB1, mL_recF bA2, mL_recF bB2, hA, hB]
end CutSound.PagesU4
end
end
