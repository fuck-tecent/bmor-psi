import Conjectures.Legendre.RedAExactDivisorModel.CertHighCost
import Conjectures.Legendre.RedAExactDivisorModel.CertInitialPack

section PartCertShift

namespace LegendreFloor.RedA.Cert

open LegendreFloor.Pack

def castAll (v : ℕ) : ℕ := v * ones bits cells
def lowPart (k : ℕ) := (1 <<< (bits*k))-1

def bandMask (cut : ℕ) : ℕ :=
  lowPart cut * ones (bits*pitch) 10

def lastTrim (a : ℕ) : ℕ :=
  bandMask (pitch-a) &&& lowPart (9*pitch)

def tight (x : ℕ) : Bool :=
  decide (x < (1 <<< (bits*cells))) &&
  decide (x &&& castAll ((1 <<< bits) - (1 <<< 66)) = 0) &&
  decide ((x + castAll (bias/4)) &&& castAll ((1 <<< bits) - (bias/2)) = blank)

def invBand (m : ℕ) : ℕ := lowPart cells - m

def keep (m x : ℕ) : ℕ :=
  (m &&& x) ||| (invBand m &&& blank)

def evenCells : ℕ := lowPart pitch * ones (bits*(pitch*2)) 5

def exchange (x y : ℕ) : ℕ :=
  (evenCells &&& x) ||| (invBand evenCells &&& y)

def blend (base v mask a l u : ℕ) : ℕ :=
  let cut := (((v >>> (bits*(pitch+a))) * u) >>> 50) &&& castAll ((1 <<< (bits-50))-1)
  base + (mask &&& (cut + castAll 1)) - (mask &&& castAll (l*2048))

def expPart (x a mask : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => blend x (expPart x a mask k) mask a (wiLo 280 1 126 a / (9-k))
      (wiHi 280 1 126 a / (9-k) + 1)

def expCode (x a : ℕ) := expPart x a (lastTrim a) 9

def series (x : ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => expCode (series x (b+1) k) b

def seriesTest (x : ℕ) (b : ℕ) : ℕ → Bool
  | 0 => tight x
  | k+1 => seriesTest x (b+1) k && tight (series x b (k+1))

end LegendreFloor.RedA.Cert

end PartCertShift

section PartCertMask

open Finset
open LegendreFloor.Pack

namespace LegendreFloor.RedA.Cert

def IsMask (m : ℕ) (p : ℕ → ℕ → Prop) [DecidableRel p] : Prop :=
  Holds bits cells m (fun k => if p (k / pitch) (k % pitch) then 2 ^ bits - 1 else 0)

theorem holds_castAll {v : ℕ} (hv : v < 2 ^ bits) :
    Holds bits cells (castAll v) (fun _ => v) := by
  exact ((holds_ones (by decide : 0 < bits) cells).const_mul v
    (fun _ _ => by simpa only [mul_one] using hv)).congr (fun _ _ => Nat.mul_one _)

theorem holds_lowPart {a n : ℕ} (ha : a ≤ n) :
    Holds bits n (lowPart a) (fun k => if k < a then 2 ^ bits - 1 else 0) := by
  apply of_digits
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.mul_le_mul_left bits ha)
    simp only [lowPart, Nat.shiftLeft_eq, one_mul]
    have hp := Nat.two_pow_pos (bits * a)
    omega
  · intro i _
    apply Nat.eq_of_testBit_eq
    intro j
    change (((lowPart a) >>> (bits * i)) % (2 ^ bits)).testBit j =
      (if i < a then 2 ^ bits - 1 else 0).testBit j
    simp only [lowPart, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < a
    · rw [ite_eq_left hi, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < bits
      · have hbit : bits * i + j < bits * a := by simp only [bits] at *; omega
        simp [hj, hbit]
      · simp [hj]
    · rw [ite_eq_right hi, Nat.zero_testBit]
      have hbit : ¬bits * i + j < bits * a := by simp only [bits] at *; omega
      simp [hbit]

private theorem ones_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    ones w (n + 1) = 1 + 2 ^ w * ones w n := by
  rw [(holds_ones hw (n + 1)).2, (holds_ones hw n).2, sum_range_succ', mul_sum, add_comm]
  simp only [one_mul, Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem holds_repeated {span a : ℕ} (hspan : 0 < span) (ha : a ≤ span) (r : ℕ) :
    Holds bits (span * r) (lowPart a * ones (bits * span) r)
      (fun k => if k % span < a then 2 ^ bits - 1 else 0) := by
  induction r with
  | zero => simp [Holds, ones]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm (span * r)]
    have heq : lowPart a * ones (bits * span) (r + 1) =
        glue bits span (lowPart a) (lowPart a * ones (bits * span) r) := by
      rw [ones_succ (Nat.mul_pos (by decide) hspan), glue, Nat.shiftLeft_eq, mul_add, mul_one,
        Nat.mul_assoc (lowPart a), Nat.mul_comm (ones (bits * span) r)]
    rw [heq]
    apply ((holds_lowPart ha).glue ih).congr
    intro i _
    by_cases hi : i < span
    · simp only [hi, ite_eq_left, Nat.mod_eq_of_lt hi]
    · have hm : (i - span) % span = i % span := by
        have hadd : i - span + span = i := Nat.sub_add_cancel (Nat.le_of_not_gt hi)
        nth_rw 2 [← hadd]
        exact (Nat.add_mod_right (i - span) span).symm
      simp [hi, hm]

theorem mask_bandMask {cut : ℕ} (hcut : cut ≤ pitch) :
    IsMask (bandMask cut) (fun _ s => s < cut) := by
  exact holds_repeated (show 0 < pitch by decide) hcut 10

theorem mask_lowPart {cut : ℕ} (hcut : cut ≤ cells) :
    IsMask (lowPart cut) (fun i s => slot i s < cut) := by
  apply (holds_lowPart hcut).congr
  intro i _
  have hslot : slot (i / pitch) (i % pitch) = i := by
    unfold slot
    exact Nat.div_add_mod i pitch
  simp only [hslot]

theorem mask_and {m n : ℕ} {p q : ℕ → ℕ → Prop} [DecidableRel p] [DecidableRel q]
    (hm : IsMask m p) (hn : IsMask n q) :
    IsMask (m &&& n) (fun i s => p i s ∧ q i s) := by
  apply (hm.band hn).congr
  intro i _
  by_cases hp : p (i / pitch) (i % pitch) <;>
    by_cases hq : q (i / pitch) (i % pitch) <;> simp [hp, hq]

theorem mask_lastTrim (a : ℕ) :
    IsMask (lastTrim a) (fun i s => i < 9 ∧ s + a < 396) := by
  apply ((mask_bandMask (Nat.sub_le pitch a)).band (holds_lowPart (n := cells) (a := 9 * pitch)
    (by decide))).congr
  intro i _
  have hrow : i < 9 * pitch ↔ i / pitch < 9 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < pitch)).symm
  have hcol : i % pitch < pitch - a ↔ i % pitch + a < 396 := by
    simp only [pitch]
    omega
  by_cases h₁ : i < 9 * pitch <;> by_cases h₂ : i % pitch < pitch - a
  · simp [h₁, h₂, hrow.mp h₁, hcol.mp h₂]
  · have h₂' : ¬ i % pitch + a < 396 := fun h => h₂ (hcol.mpr h)
    simp only [ite_eq_right h₂, ite_eq_left h₁, Nat.zero_and, and_false,
      h₂', hrow.mp h₁, ite_false]
  · have h₁' : ¬ i / pitch < 9 := fun h => h₁ (hrow.mpr h)
    simp only [ite_eq_left h₂, ite_eq_right h₁, Nat.and_zero, h₁', false_and, ite_false]
  · have h₁' : ¬ i / pitch < 9 := fun h => h₁ (hrow.mpr h)
    simp only [ite_eq_right h₂, ite_eq_right h₁, Nat.zero_and, h₁', false_and, ite_false]

theorem mask_evenCells :
    IsMask evenCells (fun i _ => i % 2 = 0) := by
  apply (holds_repeated (span := pitch * 2) (a := pitch) (by decide) (by decide) 5).congr
  intro i _
  have h : i % (pitch * 2) < pitch ↔ (i / pitch) % 2 = 0 := by
    simp only [pitch]
    omega
  simp only [h]

theorem mask_invBand {m : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p]
    (hm : IsMask m p) : IsMask (invBand m) (fun i s => ¬ p i s) := by
  have hall : Holds bits cells (lowPart cells) (fun _ => 2 ^ bits - 1) := by
    apply (holds_lowPart (n := cells) le_rfl).congr
    intro i hi
    exact ite_eq_left hi
  have h := hall.sub hm (fun i _ => by split <;> omega)
  apply h.congr
  intro i _
  by_cases hp : p (i / pitch) (i % pitch) <;> simp [hp]

def boundary (a y : ℕ) : ℕ :=
  lastTrim a &&& (bandMask (280 - y) &&& invBand (bandMask (280 - y - a)))

theorem mask_boundary (a y : ℕ) :
    IsMask (boundary a y) (fun i s => i < 9 ∧ s + a < 396 ∧ s + y < 280 ∧ 280 ≤ s + y + a) := by
  have h₁ : 280 - y ≤ pitch := by simp only [pitch]; omega
  have h₂ : 280 - y - a ≤ pitch := by simp only [pitch]; omega
  apply (mask_and (mask_lastTrim a) (mask_and (mask_bandMask h₁)
    (mask_invBand (mask_bandMask h₂)))).congr
  intro i _
  have hp : ((i / pitch < 9 ∧ i % pitch + a < 396) ∧
      (i % pitch < 280 - y ∧ ¬ i % pitch < 280 - y - a)) ↔
    (i / pitch < 9 ∧ i % pitch + a < 396 ∧ i % pitch + y < 280 ∧ 280 ≤ i % pitch + y + a) := by
    omega
  simp only [hp]

theorem digit_mask {m : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p] (hm : IsMask m p)
    {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit m i s = if p i s then 2 ^ bits - 1 else 0 := by
  have hdiv : slot i s / pitch = i := by simp only [slot, pitch]; omega
  have hmod : slot i s % pitch = s := by simp only [slot, pitch]; omega
  simpa only [planeDigit, hdiv, hmod] using hm.digit_eq (slot_lt hi hs)

private theorem holds_select {m x y : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p] {f g : ℕ → ℕ}
    (hm : IsMask m p) (hx : Holds bits cells x f) (hy : Holds bits cells y g) :
    Holds bits cells ((m &&& x) ||| (invBand m &&& y))
      (fun i => if p (i / pitch) (i % pitch) then f i else g i) := by
  apply ((hm.band hx).bor ((mask_invBand hm).band hy)).congr
  intro i hi
  by_cases hp : p (i / pitch) (i % pitch)
  · simp only [ite_eq_left hp, ite_eq_right (not_not_intro hp), Nat.zero_and, Nat.or_zero]
    rw [Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hx.1 i hi)]
  · rw [ite_eq_right hp, ite_eq_left hp, ite_eq_right hp, Nat.zero_and, Nat.zero_or,
      Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (hy.1 i hi)]

theorem holds_keep {m x : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p] {f : ℕ → ℕ}
    (hm : IsMask m p) (hx : Holds bits cells x f) :
    Holds bits cells (keep m x) (fun i => if p (i / pitch) (i % pitch) then f i else bias) :=
  holds_select hm hx (holds_castAll (show bias < 2 ^ bits by decide))

theorem holds_exchange {x y : ℕ} {f g : ℕ → ℕ}
    (hx : Holds bits cells x f) (hy : Holds bits cells y g) :
    Holds bits cells (exchange x y) (fun i => if (i / pitch) % 2 = 0 then f i else g i) :=
  holds_select mask_evenCells hx hy

theorem keep_lt {m x : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p] (hm : IsMask m p)
    (hx : x < 2 ^ (bits * cells)) : keep m x < 2 ^ (bits * cells) :=
  (holds_keep hm (of_digits hx (fun _ _ => rfl))).lt

theorem exchange_lt {x y : ℕ} (hx : x < 2 ^ (bits * cells)) (hy : y < 2 ^ (bits * cells)) :
    exchange x y < 2 ^ (bits * cells) :=
  (holds_exchange (of_digits hx (fun _ _ => rfl)) (of_digits hy (fun _ _ => rfl))).lt

theorem keep_digit {m x : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p] (hm : IsMask m p)
    (hx : x < 2 ^ (bits * cells)) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (keep m x) i s = if p i s then planeDigit x i s else bias := by
  have hdiv : slot i s / pitch = i := by simp only [slot, pitch]; omega
  have hmod : slot i s % pitch = s := by simp only [slot, pitch]; omega
  simpa only [planeDigit, hdiv, hmod] using (holds_keep hm
    (of_digits hx (fun _ _ => rfl))).digit_eq (slot_lt hi hs)

theorem exchange_digit {x y : ℕ} (hx : x < 2 ^ (bits * cells)) (hy : y < 2 ^ (bits * cells))
    {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (exchange x y) i s = if i % 2 = 0 then planeDigit x i s else planeDigit y i s := by
  have hdiv : slot i s / pitch = i := by simp only [slot, pitch]; omega
  simpa only [planeDigit, hdiv] using (holds_exchange
    (of_digits hx (fun _ _ => rfl)) (of_digits hy (fun _ _ => rfl))).digit_eq (slot_lt hi hs)

end LegendreFloor.RedA.Cert

end PartCertMask

section PartCertTight

namespace LegendreFloor.RedA.Cert

open LegendreFloor.Pack

private theorem high_mask_shift {v : ℕ} (k : ℕ) (hk : k ≤ bits) (hv : v < 2 ^ bits) :
    (v &&& ((2 : ℕ) ^ bits - 2 ^ k)) >>> k = v / 2 ^ k := by
  have hpow : (2 : ℕ) ^ (bits - k) * 2 ^ k = 2 ^ bits := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hm : ((2 : ℕ) ^ bits - 2 ^ k) >>> k = 2 ^ (bits - k) - 1 := by
    rw [Nat.shiftRight_eq_div_pow, ← hpow]
    have hsub : (2 : ℕ) ^ (bits - k) * 2 ^ k - 2 ^ k = (2 ^ (bits - k) - 1) * 2 ^ k := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [hsub, Nat.mul_div_left _ (Nat.two_pow_pos _)]
  have hd : v / 2 ^ k < 2 ^ (bits - k) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (hpow ▸ hv)
  rw [Nat.shiftRight_and_distrib, hm, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_of_lt_two_pow hd]

theorem tight_bounds {x : ℕ} (ht : tight x = true) :
    x < 2 ^ (bits * cells) ∧ ∀ k, k < cells →
      3 * (bias / 4) ≤ digit bits x k ∧ digit bits x k < 5 * (bias / 4) := by
  simp only [tight, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at ht
  obtain ⟨⟨hfit, hclear⟩, hround⟩ := ht
  have hx : Holds bits cells x (digit bits x) := of_digits hfit (fun _ _ => rfl)
  have hc := holds_castAll (show (2 : ℕ) ^ bits - 2 ^ 66 < 2 ^ bits by decide)
  have hsmall (i : ℕ) (hi : i < cells) : digit bits x i < 2 ^ 66 := by
    have hword := (hx.band hc).digit_eq hi
    rw [hclear] at hword
    have hzero : digit bits 0 i = 0 := by
      change (0 >>> (bits * i)) % (2 ^ bits) = 0
      simp
    rw [hzero] at hword
    have hdiv := high_mask_shift 66 (by decide) (hx.1 i hi)
    rw [← hword, Nat.zero_shiftRight] at hdiv
    have hd : digit bits x i / 2 ^ 66 < 1 := by rw [← hdiv]; decide
    simpa only [one_mul] using (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 66)).1 hd
  have ha := holds_castAll (show bias / 4 < 2 ^ bits by decide)
  have hsum (i : ℕ) (hi : i < cells) : digit bits x i + bias / 4 < 2 ^ bits :=
    (Nat.add_lt_add_right (hsmall i hi) _).trans_le (by decide)
  have hr := holds_castAll (show (2 : ℕ) ^ bits - bias / 2 < 2 ^ bits by decide)
  refine ⟨hfit, fun i hi => ?_⟩
  have hword := ((hx.add ha hsum).band hr).digit_eq hi
  rw [hround] at hword
  have hb : Holds bits cells blank (fun _ => bias) :=
    holds_castAll (show bias < 2 ^ bits by decide)
  rw [hb.digit_eq hi] at hword
  have hdiv := high_mask_shift (v := digit bits x i + bias / 4) 60 (by decide) (hsum i hi)
  have hmask : bias / 2 = (2 : ℕ) ^ 60 := by decide
  rw [hmask] at hword
  rw [← hword] at hdiv
  have hbdiv : bias >>> 60 = 2 := by decide
  rw [hbdiv] at hdiv
  have hl : 2 * 2 ^ 60 ≤ digit bits x i + bias / 4 :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos 60)).1 (by rw [← hdiv])
  have hhi : digit bits x i + bias / 4 < 3 * 2 ^ 60 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 60)).1 (by rw [← hdiv]; decide)
  norm_num [bias] at hl hhi ⊢
  omega

end LegendreFloor.RedA.Cert

end PartCertTight

section PartCertBlendNat

namespace LegendreFloor.RedA.Cert

open LegendreFloor.Pack

def Small (v : ℕ) : Prop :=
  v < 2 ^ (bits * cells) ∧ ∀ k, k < cells → digit bits v k < 5 * bias

theorem tight_small {v : ℕ} (hv : tight v = true) : Small v := by
  obtain ⟨hfit, hwide⟩ := tight_bounds hv
  exact ⟨hfit, fun k hk => (hwide k hk).2.trans_le (by decide)⟩

/-- Words moved into the current plane by the row and column shift. -/
def blendShift (v a k : ℕ) : ℕ :=
  if k + (pitch + a) < cells then digit bits v (k + (pitch + a)) else 0

/-- The unsigned word calculation performed by the packed update. -/
def blendLane (x v a l u : ℕ) (p : ℕ → ℕ → Prop) [DecidableRel p] (k : ℕ) : ℕ :=
  if p (k / pitch) (k % pitch) then
    digit bits x k + (blendShift v a k * u / unit + 1) - l * 2048
  else digit bits x k

theorem holds_masked {m x : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p] {f : ℕ → ℕ}
    (hm : IsMask m p) (hx : Holds bits cells x f) :
    Holds bits cells (m &&& x) (fun i => if p (i / pitch) (i % pitch) then f i else 0) := by
  apply (hm.band hx).congr
  intro i hi
  by_cases hp : p (i / pitch) (i % pitch)
  · rw [ite_eq_left hp, ite_eq_left hp, Nat.land_comm,
      Nat.and_two_pow_sub_one_of_lt_two_pow (hx.1 i hi)]
  · rw [ite_eq_right hp, ite_eq_right hp, Nat.zero_and]

theorem holds_blend {x v mask a l u : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p]
    (hx : tight x = true) (hv : Small v) (hm : IsMask mask p) (hl : l ≤ u) (hu : u * 10 ≤ 7 * unit) :
    Holds bits cells (blend x v mask a l u) (blendLane x v a l u p) ∧
      ∀ k, k < cells → blendLane x v a l u p k < 5 * bias := by
  obtain ⟨hxfit, hxwide⟩ := tight_bounds hx
  have huv : u ≤ 7 * unit / 10 := (Nat.le_div_iff_mul_le (by decide)).2 hu
  have hlv : l * 2048 ≤ 3 * (bias / 4) :=
    (Nat.mul_le_mul_right 2048 (hl.trans huv)).trans (by decide)
  have hx' : Holds bits cells x (digit bits x) := of_digits hxfit (fun _ _ => rfl)
  have hv' : Holds bits cells v (digit bits v) := of_digits hv.1 (fun _ _ => rfl)
  have hs : Holds bits cells (v >>> (bits * (pitch + a))) (blendShift v a) := hv'.drop (pitch + a)
  have ha (k : ℕ) : blendShift v a k ≤ 5 * bias := by
    unfold blendShift
    split
    · exact (hv.2 _ (by assumption)).le
    · exact Nat.zero_le _
  have hproduct (k : ℕ) : blendShift v a k * u ≤ (5 * bias) * (7 * unit / 10) :=
    Nat.mul_le_mul (ha k) huv
  have hprod (k : ℕ) : u * blendShift v a k < 2 ^ bits := by
    rw [Nat.mul_comm]
    exact (hproduct k).trans_lt (by decide)
  have hm' : Holds bits cells ((v >>> (bits * (pitch + a))) * u)
      (fun k => u * blendShift v a k) := by
    rw [Nat.mul_comm]
    exact hs.const_mul u (fun k _ => hprod k)
  let cut := (((v >>> (bits * (pitch + a))) * u) >>> 50) &&& castAll ((1 <<< (bits - 50)) - 1)
  have hcut : Holds bits cells cut (fun k => blendShift v a k * u / unit) := by
    apply (hm'.shr (by decide : 0 < bits) (by decide : 50 ≤ bits)).congr
    intro k _
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]
    rfl
  have hdiv (k : ℕ) : blendShift v a k * u / unit ≤ ((5 * bias) * (7 * unit / 10)) / unit :=
    Nat.div_le_div_right (hproduct k)
  have hplus : Holds bits cells (cut + castAll 1) (fun k => blendShift v a k * u / unit + 1) :=
    hcut.add (holds_castAll (by decide)) (fun k _ => (Nat.succ_le_succ (hdiv k)).trans_lt (by decide))
  have hadd := holds_masked hm hplus
  have hsub := holds_masked hm (holds_castAll (hlv.trans_lt (by decide)))
  have hword (k : ℕ) (hk : k < cells) :
      digit bits x k + (if p (k / pitch) (k % pitch) then blendShift v a k * u / unit + 1 else 0) <
        5 * bias := by
    have hplus_le : (if p (k / pitch) (k % pitch) then blendShift v a k * u / unit + 1 else 0) ≤
        ((5 * bias) * (7 * unit / 10)) / unit + 1 := by
      split
      · exact Nat.succ_le_succ (hdiv k)
      · exact Nat.zero_le _
    exact (Nat.add_lt_add_of_lt_of_le (hxwide k hk).2 hplus_le).trans_le (by decide)
  have hsum := hx'.add hadd (fun k hk => (hword k hk).trans_le (by decide))
  have hres := hsum.sub hsub (fun k hk => by
    by_cases hp : p (k / pitch) (k % pitch)
    · rw [ite_eq_left hp, ite_eq_left hp]
      exact (hlv.trans (hxwide k hk).1).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hp]
      exact Nat.zero_le _)
  have hcongr (k : ℕ) :
      digit bits x k + (if p (k / pitch) (k % pitch) then blendShift v a k * u / unit + 1 else 0) -
        (if p (k / pitch) (k % pitch) then l * 2048 else 0) = blendLane x v a l u p k := by
    by_cases hp : p (k / pitch) (k % pitch) <;> simp [blendLane, hp]
  refine ⟨hres.congr (fun k _ => hcongr k), fun k hk => ?_⟩
  rw [← hcongr]
  exact (Nat.sub_le _ _).trans_lt (hword k hk)

theorem blend_digit {x v mask a l u : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p]
    (hx : tight x = true) (hv : Small v) (hm : IsMask mask p)
    (hp : ∀ i s, i ≤ 9 → s ≤ 395 → p i s → i < 9 ∧ s + a < 396)
    (hl : l ≤ u) (hu : u * 10 ≤ 7 * unit) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (blend x v mask a l u) i s =
      if p i s then planeDigit x i s + (planeDigit v (i+1) (s+a) * u / unit + 1) - l * 2048
      else planeDigit x i s := by
  have h := (holds_blend (a := a) hx hv hm hl hu).1.digit_eq (slot_lt hi hs)
  have hdiv : slot i s / pitch = i := by simp only [slot, pitch]; omega
  have hmod : slot i s % pitch = s := by simp only [slot, pitch]; omega
  rw [show planeDigit (blend x v mask a l u) i s = blendLane x v a l u p (slot i s) from h]
  unfold blendLane
  simp only [hdiv, hmod, planeDigit]
  by_cases hps : p i s
  · have hactive := hp i s hi hs hps
    have hslot : slot i s + (pitch + a) = slot (i+1) (s+a) := by simp only [slot, pitch]; omega
    have hnext : slot (i+1) (s+a) < cells := slot_lt (by omega) (by omega)
    simp only [ite_eq_left hps, blendShift, hslot, ite_eq_left hnext]
  · simp only [ite_eq_right hps]

theorem blend_small {x v mask a l u : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p]
    (hx : tight x = true) (hv : Small v) (hm : IsMask mask p)
    (_hp : ∀ i s, i ≤ 9 → s ≤ 395 → p i s → i < 9 ∧ s + a < 396)
    (hl : l ≤ u) (hu : u * 10 ≤ 7 * unit) : Small (blend x v mask a l u) := by
  obtain ⟨hpack, hwidth⟩ := holds_blend (a := a) hx hv hm hl hu
  exact ⟨hpack.lt, fun k hk => (hpack.digit_eq hk).trans_lt (hwidth k hk)⟩

end LegendreFloor.RedA.Cert

end PartCertBlendNat

section PartCertSeries

namespace LegendreFloor.RedA.Cert

private def coeffTest : ℕ → Bool
  | 0 => true
  | k+1 => coeffTest k && decide ((wiHi 280 1 126 (k+1) + 1) * 10 ≤ 7 * unit)

private theorem coeff_all : coeffTest 125 = true := by decide +kernel

private theorem coeff_of_test {a n : ℕ} (hb : 1 ≤ a) (hn : a ≤ n) (hc : coeffTest n = true) :
    (wiHi 280 1 126 a + 1) * 10 ≤ 7 * unit := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [coeffTest, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases Nat.eq_or_lt_of_le hn with h|h
    · subst a; exact hc.2
    · exact ih (by omega) hc.1

private theorem coeff_lo (a : ℕ) : wiLo 280 1 126 a ≤ wiHi 280 1 126 a := by
  unfold wiHi
  split
  · omega
  · rename_i h; simp [wiLo,h]

private theorem round_up {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) / d ≤ ((n/d + 1 : ℕ) : ℝ) := by
  have h : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).2
  exact_mod_cast h.le

private theorem loW_bounds (a : ℕ) :
    (wiLo 280 1 126 a : ℝ) ≤ loW a * unit ∧ loW a * unit ≤ (wiHi 280 1 126 a : ℝ) := by
  have h := gradeLimit_bounds (K := 280) (first := 1) (last := 126) (by decide) (by decide) a
  exact ⟨(div_le_iff₀ unit_pos).mp h.1, (le_div_iff₀ unit_pos).mp h.2⟩

private theorem loW_div_bounds {a d : ℕ} (hd : 0 < d) :
    ((wiLo 280 1 126 a / d : ℕ) : ℝ) ≤ loW a / d * unit ∧
    loW a / d * unit ≤ ((wiHi 280 1 126 a / d + 1 : ℕ) : ℝ) := by
  rw [div_mul_eq_mul_div]
  have hu := loW_bounds a
  have hd' : (0 : ℝ) ≤ d := by positivity
  exact ⟨le_trans (Nat.cast_div_le (α := ℝ)) (div_le_div_of_nonneg_right hu.1 hd'),
    le_trans (div_le_div_of_nonneg_right hu.2 hd') (round_up hd)⟩

private theorem weighted_bound {x v l u : ℕ} {a b c : ℝ}
    (hx : (bias : ℝ) + unit * a ≤ x) (hv : (bias : ℝ) + unit * b ≤ v)
    (hc : (l : ℝ) ≤ c * unit ∧ c * unit ≤ u) :
    (bias : ℝ) + unit * (a + c * b) ≤ ((x + (v*u/unit + 1) - l*2048 : ℕ) : ℝ) := by
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg l) hc.1) unit_pos
  have hv' : (v : ℝ) * c ≤ ((v*u/unit + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (round_up (by decide : 0 < unit))
    rw [Nat.cast_mul, le_div_iff₀ unit_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg _)
  have hbudget : (l : ℝ)*2048 ≤ c * bias := by
    rw [show (bias : ℝ) = (unit : ℝ) * 2048 by norm_num [bias,unit], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc.1 (by norm_num)
  have hn : x + (v*u/unit + 1) ≤ x + (v*u/unit + 1) - l*2048 + l*2048 := by omega
  have hn' : (x : ℝ) + ((v*u/unit + 1 : ℕ) : ℝ) ≤
      ((x + (v*u/unit + 1) - l*2048 : ℕ) : ℝ) + (l : ℝ) * 2048 := by exact_mod_cast hn
  linarith only [hx, mul_le_mul_of_nonneg_left hv hc0, hv', hbudget, hn']

private theorem blend_covers {x v mask a l u : ℕ} {p : ℕ → ℕ → Prop} [DecidableRel p]
    {F G : GradeField} {c : ℝ}
    (hx : tight x = true) (hv : Small v) (hm : IsMask mask p)
    (hp : ∀ i s, i ≤ 9 → s ≤ 395 → p i s → i < 9 ∧ s+a < 396)
    (hl : l ≤ u) (hu : u*10 ≤ 7*unit) (hF : Covers x F) (hG : Covers v G)
    (hc : (l : ℝ) ≤ c * unit ∧ c * unit ≤ u) :
    Covers (blend x v mask a l u)
      (fun i s => F i s + if p i s then c * G (i+1) (s+a) else 0) := by
  intro i s hi hs
  dsimp only
  rw [blend_digit hx hv hm hp hl hu hi hs]
  by_cases h : p i s
  · simp only [ite_eq_left h]
    obtain ⟨h₁,h₂⟩ := hp i s hi hs h
    exact weighted_bound (hF i s hi hs) (hG (i+1) (s+a) (by omega) (by omega)) hc
  · simp only [ite_eq_right h, add_zero]
    exact hF i s hi hs

theorem trigger_covers {x v a y : ℕ} {F G : GradeField}
    (ha : 1 ≤ a) (hu : a < 126) (ht : tight x = true) (hv : tight v = true)
    (hc : Covers x F) (hg : Covers v G) (hs : GradeSupported 9 395 G) :
    Covers (blend x v (boundary a y) a (wiLo 280 1 126 a) (wiHi 280 1 126 a))
      (F + absoluteTrigger 280 y a (loW a) G) := by
  have hm := coeff_of_test ha (show a ≤ 125 by omega) coeff_all
  have hb := blend_covers (a := a) ht (tight_small hv) (mask_boundary a y)
    (fun _ _ _ _ h => ⟨h.1,h.2.1⟩) (coeff_lo a) (by omega) hc hg (loW_bounds a)
  intro i s hi hss
  specialize hb i s hi hss
  simp only [Pi.add_apply, absoluteTrigger, maskVisible, shiftGrade, maskBeyond]
  by_cases hcut : i < 9 ∧ s+a < 396
  · have hsum : s+a+y = s+y+a := by omega
    by_cases hlt : s+y < 280
    · by_cases hv' : s+y+a < 280 <;>
        simpa only [hcut.1,hcut.2,hlt,hsum,← not_lt,hv',not_false_eq_true,not_true_eq_false,
          and_true,true_and,ite_true,ite_false,mul_zero] using hb
    · simpa [hlt] using hb
  · have hzero := hs (i+1) (s+a) (by omega)
    simpa [hzero] using hb

private theorem expPart_both {x a : ℕ} {F : GradeField}
    (ha : 1 ≤ a) (hu : a < 126) (ht : tight x = true)
    (hc : Covers x F) (hf : GradeSupported 9 395 F) (k : ℕ) (hk : k ≤ 9) :
    Small (expPart x a (lastTrim a) k) ∧
      Covers (expPart x a (lastTrim a) k) (hornerShift 9 a (loW a) F k) := by
  induction k with
  | zero => exact ⟨tight_small ht,hc⟩
  | succ k ih =>
    obtain ⟨hv,hg⟩ := ih (by omega)
    have hhl : wiLo 280 1 126 a / (9-k) ≤ wiHi 280 1 126 a / (9-k) + 1 :=
      (Nat.div_le_div_right (coeff_lo a)).trans (Nat.le_succ _)
    have hhu : (wiHi 280 1 126 a / (9-k) + 1)*10 ≤ 7*unit := by
      have hlim := coeff_of_test ha (show a ≤ 125 by omega) coeff_all
      have := Nat.div_le_self (wiHi 280 1 126 a) (9-k)
      omega
    rw [expPart]
    refine ⟨blend_small (a := a) ht hv (mask_lastTrim a) (fun _ _ _ _ h => h) hhl hhu, ?_⟩
    have hb := blend_covers (a := a) ht hv (mask_lastTrim a) (fun _ _ _ _ h => h)
      hhl hhu hc hg (loW_div_bounds (a := a) (by omega : 0 < 9-k))
    intro i s hi hs
    specialize hb i s hi hs
    rw [hornerShift]
    by_cases hv' : i < 9 ∧ s+a < 396
    · simpa only [ite_eq_left hv'] using hb
    · have hz := hornerShift_supported (a := a) (loW a) hf k (i+1) (s+a) (by omega)
      simpa only [ite_eq_right hv', hz, mul_zero] using hb

theorem expCode_covers {x a : ℕ} {F : GradeField} (ha : 1 ≤ a) (hu : a < 126)
    (ht : tight x = true) (hc : Covers x F) (hf : GradeSupported 9 395 F) :
    Covers (expCode x a) (expShift 9 a (loW a) F) := by
  rw [← hornerShift_eq_expShift]
  exact (expPart_both ha hu ht hc hf 9 le_rfl).2

theorem seriesTest_tight {x b n : ℕ} (ht : seriesTest x b n = true) :
    tight (series x b n) = true := by
  cases n with
  | zero => exact ht
  | succ k => exact (Bool.and_eq_true _ _ |>.mp ht).2

private theorem expShifts_support_aux {b n : ℕ} {F : GradeField} (hf : GradeSupported 9 395 F) :
    GradeSupported 9 395 (expShifts 9 loW b n F) := by
  induction n generalizing b with
  | zero => exact hf
  | succ k ih => exact expShift_supported _ (ih (b := b+1))

theorem series_covers {x b n : ℕ} {F : GradeField}
    (hb : 1 ≤ b) (hn : b+n ≤ 126) (ht : seriesTest x b n = true)
    (hc : Covers x F) (hf : GradeSupported 9 395 F) :
    Covers (series x b n) (expShifts 9 loW b n F) := by
  induction n generalizing b with
  | zero => exact hc
  | succ k ih =>
    have ht' := (Bool.and_eq_true _ _ |>.mp ht).1
    rw [expShifts, series]
    exact expCode_covers hb (by omega) (seriesTest_tight ht')
      (ih (b := b+1) (by omega) (by omega) ht') (expShifts_support_aux hf)

end LegendreFloor.RedA.Cert

end PartCertSeries

section PartCertCenter

namespace LegendreFloor.RedA.Cert

private def centerKeep (x y : ℕ) : ℕ := keep (bandMask (280-y)) (series x 1 125)

def centerStart (xp xm y : ℕ) : ℕ := exchange (centerKeep xp y) (centerKeep xm y)

def centerCode (xp xm y : ℕ) (pos : Bool) : ℕ :=
  let u := series (centerStart xp xm y) 1 125
  let v := series (centerStart xm xp y) 1 125
  if pos then exchange u v else exchange v u

def centerTest (xp xm y : ℕ) : Bool :=
  seriesTest xp 1 125 && seriesTest xm 1 125 &&
  seriesTest (centerStart xp xm y) 1 125 && seriesTest (centerStart xm xp y) 1 125 &&
  tight (centerCode xp xm y true) && tight (centerCode xp xm y false)

theorem centerCode_tight {xp xm y : ℕ} (ht : centerTest xp xm y = true) (pos : Bool) :
    tight (centerCode xp xm y pos) = true := by
  simp only [centerTest,Bool.and_eq_true] at ht
  cases pos
  · exact ht.2
  · exact ht.1.2

private theorem keep_covers {x y : ℕ} {F : GradeField}
    (hx : x < 2^(bits*cells)) (hc : Covers x F) :
    Covers (keep (bandMask (280-y)) x) (maskVisible 280 y F) := by
  intro i s hi hs
  have hm := mask_bandMask (show 280-y ≤ pitch by unfold pitch; omega)
  rw [keep_digit hm hx hi hs, maskVisible]
  have he : s < 280-y ↔ s+y < 280 := by omega
  by_cases h : s+y < 280
  · simpa only [ite_eq_left h, ite_eq_left (he.mpr h)] using hc i s hi hs
  · simp [h,mt he.mp h]

private theorem exchange_covers {x y : ℕ} {F : GradeField}
    (hx : x < 2^(bits*cells)) (hy : y < 2^(bits*cells))
    (hc : Covers x F) (hd : Covers y (fun i s => -F i s)) : Covers (exchange x y) (alt F) := by
  intro i s hi hs
  rw [exchange_digit hx hy hi hs, alt, neg_one_pow_eq_ite]
  by_cases h : i % 2 = 0
  · simpa only [ite_eq_left h, ite_eq_left (Nat.even_iff.mpr h), one_mul] using hc i s hi hs
  · simpa only [ite_eq_right h, ite_eq_right (mt Nat.even_iff.mp h), neg_one_mul] using hd i s hi hs

private theorem expShifts_supported {N T : ℕ} (w : ℕ → ℝ) (b l : ℕ) {F : GradeField}
    (hF : GradeSupported N T F) : GradeSupported N T (expShifts N w b l F) := by
  induction l generalizing b with
  | zero => exact hF
  | succ l ih => exact expShift_supported _ (ih _)

private theorem alt_supported {N T : ℕ} {F : GradeField} (hF : GradeSupported N T F) :
    GradeSupported N T (alt F) := by
  intro i s h
  simp [alt,hF i s h]

private theorem neg_supported {N T : ℕ} {F : GradeField} (hF : GradeSupported N T F) :
    GradeSupported N T (fun i s => -F i s) := by
  intro i s h
  simp [hF i s h]

private theorem expShifts_field_neg (N : ℕ) (w : ℕ → ℝ) (b l : ℕ) (F : GradeField) :
    expShifts N w b l (fun i s => -F i s) = fun i s => -expShifts N w b l F i s := by
  induction l generalizing b with
  | zero => rfl
  | succ l ih =>
    rw [expShifts,expShifts,ih]
    funext i s
    simp only [expShift,mul_neg,Finset.sum_neg_distrib]

private theorem maskVisible_neg (K y : ℕ) (F : GradeField) :
    maskVisible K y (fun i s => -F i s) = fun i s => -maskVisible K y F i s := by
  funext i s
  by_cases hv : s+y < K <;> simp [maskVisible,hv]

private theorem alt_neg (F : GradeField) :
    alt (fun i s => -F i s) = fun i s => -alt F i s := by
  funext i s
  exact mul_neg _ _

private theorem centerStart_covers {xp xm y : ℕ} {F : GradeField} (hF : GradeSupported 9 395 F)
    (hp : Covers xp F) (hm : Covers xm (fun i s => -F i s))
    (htp : seriesTest xp 1 125 = true) (htm : seriesTest xm 1 125 = true) :
    Covers (centerStart xp xm y) (alt (maskVisible 280 y (expShifts 9 loW 1 125 F))) := by
  have hxp := (tight_bounds (seriesTest_tight htp)).1
  have hxm := (tight_bounds (seriesTest_tight htm)).1
  have hx := keep_covers (y := y) hxp (series_covers (by decide) (by decide) htp hp hF)
  have hy := keep_covers (y := y) hxm (series_covers (by decide) (by decide) htm hm (neg_supported hF))
  rw [expShifts_field_neg,maskVisible_neg] at hy
  have hmask := mask_bandMask (show 280-y ≤ pitch by unfold pitch; omega)
  exact exchange_covers (keep_lt hmask hxp) (keep_lt hmask hxm) hx hy

theorem centerCode_covers {xp xm y h : ℕ} {p : ProjectionData}
    (hp : Covers xp (centerField p h y)) (hm : Covers xm (fun i s => -centerField p h y i s))
    (ht : centerTest xp xm y = true) (pos : Bool) :
    Covers (centerCode xp xm y pos) (fun i s => highSign pos * centerScan p h y i s) := by
  simp only [centerTest,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨htp,htm⟩,htp'⟩,htm'⟩,_⟩,_⟩ := ht
  have hF := centerField_supported p h y
  have hxp := centerStart_covers (y := y) hF hp hm htp htm
  have hmm : Covers xp (fun i s => -(-centerField p h y i s)) := by simpa only [neg_neg] using hp
  have hxm := centerStart_covers (y := y) (neg_supported hF) hm hmm htm htp
  have hpSupport := alt_supported (maskVisible_supported (K := 280) (y := y)
    (expShifts_supported loW 1 125 hF))
  have hmSupport := alt_supported (maskVisible_supported (K := 280) (y := y)
    (expShifts_supported loW 1 125 (neg_supported hF)))
  have hp' := series_covers (by decide) (by decide) htp' hxp hpSupport
  have hm' := series_covers (by decide) (by decide) htm' hxm hmSupport
  rw [expShifts_field_neg,maskVisible_neg,alt_neg,expShifts_field_neg] at hm'
  have hfitp := (tight_bounds (seriesTest_tight htp')).1
  have hfitm := (tight_bounds (seriesTest_tight htm')).1
  cases pos
  · have hp'' : Covers (series (centerStart xp xm y) 1 125)
        (fun i s => -(-expShifts 9 loW 1 125
          (alt (maskVisible 280 y (expShifts 9 loW 1 125 (centerField p h y)))) i s)) := by
        simpa only [neg_neg] using hp'
    have hc := exchange_covers hfitm hfitp hm' hp''
    rw [alt_neg, ← centerScan_eq_alt] at hc
    simpa only [centerCode, highSign, Bool.false_eq_true, ite_false, neg_one_mul] using hc
  · have hc := exchange_covers hfitp hfitm hp' hm'
    rw [← centerScan_eq_alt] at hc
    simpa only [centerCode, highSign, ite_true, one_mul] using hc

end LegendreFloor.RedA.Cert

end PartCertCenter

section PartCertForward

open Finset

namespace LegendreFloor.RedA.Cert

/-- The successive suffix planes, including the starting plane at the end. -/
def suffixCodes (g a : ℕ) : ℕ → List ℕ
  | 0 => [g]
  | n + 1 =>
    let rest := suffixCodes g (a + 1) n
    expCode (rest.headD g) a :: rest

theorem suffixCodes_head (g a n : ℕ) :
    (suffixCodes g a n).headD g = series g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [suffixCodes, List.headD_cons, ih, series]

theorem suffixCodes_tight (g a n : ℕ) :
    (suffixCodes g a n).all tight = seriesTest g a n := by
  induction n generalizing a with
  | zero => simp [suffixCodes, seriesTest]
  | succ n ih =>
    rw [suffixCodes, List.all_cons, suffixCodes_head, ih, seriesTest,
      Bool.and_comm, series]

def forwardBlend (x v a y : ℕ) : ℕ :=
  blend x v (boundary a y) a (wiLo 280 1 126 a) (wiHi 280 1 126 a)

/-- Run the forward recurrence with the suffix planes in ascending grade order. -/
def forwardRun (y : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ × Bool
  | 0, x, _, _ => (x, tight x)
  | _ + 1, x, _, [] => (x, false)
  | n + 1, x, a, v :: rest =>
    let r := forwardBlend x v a y
    let next := forwardRun y n (expCode r a) (a + 1) rest
    (next.1, (tight x && tight r) && next.2)

def forwardEval (g y : ℕ) : ℕ × Bool :=
  let vs := suffixCodes g 1 125
  let result := forwardRun y 125 blank 1 vs
  (result.1, vs.all tight && result.2)

def forwardCode (g y : ℕ) : ℕ := (forwardEval g y).1

def forwardTest (g y : ℕ) : Bool := (forwardEval g y).2

theorem forwardTest_series {g y : ℕ} (ht : forwardTest g y = true) :
    seriesTest g 1 125 = true := by
  unfold forwardTest forwardEval at ht
  rw [Bool.and_eq_true, suffixCodes_tight] at ht
  exact ht.1

private theorem forwardRun_tight (y n x a : ℕ) (vs : List ℕ)
    (ht : (forwardRun y n x a vs).2 = true) : tight (forwardRun y n x a vs).1 = true := by
  induction n generalizing x a vs with
  | zero => exact ht
  | succ n ih =>
    cases vs with
    | nil => simp [forwardRun] at ht
    | cons v rest =>
      simp only [forwardRun, Bool.and_eq_true] at ht ⊢
      exact ih _ _ _ ht.2

theorem forwardTest_tight {g y : ℕ} (ht : forwardTest g y = true) :
    tight (forwardCode g y) = true := by
  unfold forwardTest forwardEval at ht
  rw [Bool.and_eq_true] at ht
  change tight (forwardRun y 125 blank 1 (suffixCodes g 1 125)).1 = true
  exact forwardRun_tight y 125 blank 1 (suffixCodes g 1 125) ht.2

noncomputable section

private theorem forward_supported {G : GradeField} (hG : GradeSupported 9 395 G)
    (y a : ℕ) :
    GradeSupported 9 395 (absoluteForward 9 395 280 y loW (Ico 1 126) G a) := by
  induction a with
  | zero => intro i s h; rfl
  | succ a ih =>
    rw [absoluteForward]
    split_ifs
    · apply expShift_supported
      intro i s hs
      have h := absoluteTrigger_supported (K := 280) (y := y) (a := a) (loW a) (gradeConvolve_supported
        (cellWeights loW (suffixCells (Ico 1 126) a)) hG) i s hs
      change absoluteForward 9 395 280 y loW (Ico 1 126) G a i s +
        absoluteTrigger 280 y a (loW a) (absoluteSuffix 9 395 loW (Ico 1 126) G a) i s = 0
      rw [ih i s hs, absoluteSuffix, h, add_zero]
    · exact ih

private theorem suffix_eq_expShifts {a n : ℕ} {G : GradeField} (ha : 1 ≤ a)
    (han : a + n = 126) (hG : GradeSupported 9 395 G) :
    expShifts 9 loW a n G = absoluteSuffix 9 395 loW (Ico 1 126) G a := by
  rw [expShifts_eq_gradeConvolve _ _ _ hG, absoluteSuffix, han]
  congr 2
  ext i
  simp only [suffixCells, mem_filter, mem_Ico]
  omega

private theorem forwardRun_covers {g : ℕ} {G : GradeField} (hg : Covers g G)
    (hG : GradeSupported 9 395 G) (y n a x : ℕ) (ha : 1 ≤ a) (han : a + n = 126)
    (hs : seriesTest g a n = true) (ht : (forwardRun y n x a (suffixCodes g a n)).2 = true)
    (hx : Covers x (absoluteForward 9 395 280 y loW (Ico 1 126) G a)) :
    Covers (forwardRun y n x a (suffixCodes g a n)).1
      (absoluteForward 9 395 280 y loW (Ico 1 126) G 126) := by
  induction n generalizing a x with
  | zero =>
    have ha' : a = 126 := by omega
    simpa only [ha', forwardRun] using hx
  | succ n ih =>
    have hau : a < 126 := by omega
    have ha1 : 1 ≤ a + 1 := by omega
    have ha1n : a + 1 + n = 126 := by omega
    let v := series g a (n + 1)
    let H := absoluteForward 9 395 280 y loW (Ico 1 126) G a
    let S := absoluteSuffix 9 395 loW (Ico 1 126) G a
    let P := H + absoluteTrigger 280 y a (loW a) S
    let r := forwardBlend x v a y
    have hv : Covers v S := by
      change Covers v (absoluteSuffix 9 395 loW (Ico 1 126) G a)
      rw [← suffix_eq_expShifts ha han hG]
      exact series_covers ha han.le hs hg hG
    have hS : GradeSupported 9 395 S := gradeConvolve_supported _ hG
    have hvt : tight v = true := seriesTest_tight hs
    rw [suffixCodes, suffixCodes_head] at ht ⊢
    change ((tight x && tight r) &&
      (forwardRun y n (expCode r a) (a + 1) (suffixCodes g (a + 1) n)).2) = true at ht
    rw [Bool.and_eq_true, Bool.and_eq_true] at ht
    have hr : Covers r P := trigger_covers ha hau ht.1.1 hvt hx hv hS
    have hP : GradeSupported 9 395 P := by
      intro i s his
      change absoluteForward 9 395 280 y loW (Ico 1 126) G a i s +
        absoluteTrigger 280 y a (loW a) S i s = 0
      rw [forward_supported hG y a i s his, absoluteTrigger_supported (loW a) hS i s his, add_zero]
    have hp := expCode_covers ha hau ht.1.2 hr hP
    have hstep : absoluteForward 9 395 280 y loW (Ico 1 126) G (a + 1) =
        expShift 9 a (loW a) P := by
      rw [absoluteForward, ite_eq_left (mem_Ico.mpr ⟨ha, hau⟩)]
    rw [← hstep] at hp
    rw [seriesTest, Bool.and_eq_true] at hs
    exact ih (a + 1) (expCode r a) ha1 ha1n hs.1 ht.2 hp

theorem forwardCode_covers {g y h : ℕ} {p : ProjectionData}
    (hg : Covers g (riskField p h y)) (ht : forwardTest g y = true) :
    Covers (forwardCode g y)
      (absoluteForward 9 395 280 y loW (Ico 1 126) (riskField p h y) 126) := by
  have hs := forwardTest_series ht
  unfold forwardTest forwardEval at ht
  rw [Bool.and_eq_true] at ht
  exact forwardRun_covers hg (riskField_supported p h y) y 125 1 blank (by decide) rfl hs ht.2
    blank_covers

end

end LegendreFloor.RedA.Cert

end PartCertForward

section PartCertSlice

namespace LegendreFloor.RedA.Cert

/-- Compare all visible entries with the table, retaining the two extra biases
from summing the center, unshifted radius and forward correction. -/
def sliceCompare (table : HighTable) (h y : ℕ) (pos : Bool) (x g v : ℕ) : Bool :=
  (List.range 10).all fun i =>
    (List.range (280-y)).all fun s =>
      decide (planeDigit x i s + planeDigit g i s + planeDigit v i s ≤
        2*bias + 2^18 * readHigh table pos i s h y)

def sliceCheck (table : HighTable) (h y xp xm g : ℕ) : Bool :=
  centerTest xp xm y && forwardTest g y &&
  sliceCompare table h y true (centerCode xp xm y true) g (forwardCode g y) &&
  sliceCompare table h y false (centerCode xp xm y false) g (forwardCode g y)

private theorem sliceCompare_le {table : HighTable} {h y x g v : ℕ} {pos : Bool}
    (ht : sliceCompare table h y pos x g v = true) {i s : ℕ} (hi : i ≤ 9) (hs : s+y < 280) :
    planeDigit x i s + planeDigit g i s + planeDigit v i s ≤
      2*bias + 2^18 * readHigh table pos i s h y := by
  simp only [sliceCompare,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact ht i (by omega) s (by omega)

private theorem sliceCheck_test {table : HighTable} {h y xp xm g : ℕ}
    (ht : sliceCheck table h y xp xm g = true) (pos : Bool) :
    centerTest xp xm y = true ∧ forwardTest g y = true ∧
      sliceCompare table h y pos (centerCode xp xm y pos) g (forwardCode g y) = true := by
  simp only [sliceCheck,Bool.and_eq_true] at ht
  exact ⟨ht.1.1.1,ht.1.1.2,by cases pos; exact ht.2; exact ht.1.2⟩

private theorem slice_combine {x g v w : ℕ} {a b c d : ℝ}
    (hx : (bias : ℝ) + unit * a ≤ x) (hg : (bias : ℝ) + unit * b ≤ g)
    (hv : (bias : ℝ) + unit * c ≤ v) (hd : d ≤ a + (b+c))
    (hw : x + g + v ≤ 2*bias + 2^18 * w) :
    (highBias : ℝ) + highUnit * d ≤ w := by
  have hw' : (x : ℝ) + g + v ≤ 2*(bias : ℝ) + 2^18 * w := by exact_mod_cast hw
  norm_num only [bias, unit, highBias, highUnit] at hx hg hv hw' ⊢
  linarith only [hx,hg,hv,hd,hw']

theorem sliceCheck_bound {table : HighTable} {h y xp xm g : ℕ}
    (hp : Covers xp (centerField instanceData h y))
    (hm : Covers xm (fun i s => -centerField instanceData h y i s))
    (hg : Covers g (riskField instanceData h y))
    (ht : sliceCheck table h y xp xm g = true)
    (pos : Bool) {i s : ℕ} (hi : i ≤ 9) (hs : s+y < 280) :
    (highBias : ℝ) + highUnit * instanceData.lowSlice (highSign pos) i s h y ≤
      (readHigh table pos i s h y : ℝ) := by
  obtain ⟨hc,hf,hw⟩ := sliceCheck_test ht pos
  have hs' : s ≤ 395 := by omega
  have hd := instance_lowSlice_le_scans (h := h) (i := i) (highSign pos) hs
  simp only [riskScan,Pi.add_apply,maskVisible,ite_eq_left hs] at hd
  exact slice_combine (centerCode_covers hp hm hc pos i s hi hs') (hg i s hi hs')
    (forwardCode_covers hg hf i s hi hs') hd (sliceCompare_le hw hi hs)

end LegendreFloor.RedA.Cert

end PartCertSlice
