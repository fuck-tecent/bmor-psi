import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.RoughEngine0

open scoped BigOperators

namespace TA31D

universe u

def mkBandScRun (val mask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, j, acc =>
    let acc' := if Nat.land mask 1 = 0 then acc else Nat.add acc (Nat.shiftLeft val (Nat.mul 128 j))
    mkBandScRun val (Nat.shiftRight mask 1) n (Nat.add j 1) acc'

def mkBandSc : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (cnt, mask, val) :: rest, j, acc =>
    mkBandSc rest (Nat.add j cnt) (mkBandScRun val mask cnt j acc)

def bandScA : ℕ := mkBandSc [(53, 0x1ffffffffffffe, 55029268480), (59, 0x7fffffffffffffe, 50197430272)] 0 0
def bandScB : ℕ := mkBandSc [(61, 0x1ffffffffffffffe, 49392123904), (67, 0x7fffffffffffffffe, 45634027520)] 0 0
def bandScC : ℕ := mkBandSc [(71, 0x7ffffffffffffffffe, 45097156608), (73, 0x1fffffffffffffffffe, 43218108416)] 0 0
def bandScD : ℕ := mkBandSc [(79, 0x7ffffffffffffffffffe, 40265318400), (83, 0x7fffffffffffffffffffe, 38923141120)] 0 0
def bandScE : ℕ := mkBandSc [(89, 0x1fffffffffffffffffffffe, 36775657472), (97, 0x1fffffffffffffffffffffffe, 35165044736)] 0 0
def bandScF : ℕ := mkBandSc [(101, 0x1ffffffffffffffffffffffffe, 33285996544), (103, 0x7ffffffffffffffffffffffffe, 33822867456)] 0 0

def grpBandSc (g : ℕ) : ℕ :=
  if g = 0 then bandScA else if g = 1 then bandScB else if g = 2 then bandScC
  else if g = 3 then bandScD else if g = 4 then bandScE else bandScF

def clsMetaCheck (c : ℕ) : Bool :=
  let g := clsGrp c
  let L := grpLen g
  let lane := clsLane c
  let q := clsQ c
  let a := clsA c
  let k := clsLaneInQ c
  let okBasic :=
    Nat.blt g 6 &&
    Nat.blt lane L &&
    Nat.beq (clsShSeg c) (grpShSeg g) &&
    Nat.beq (clsW c) (grpW g) &&
    Nat.beq (clsFirst c) (grpFirst g) &&
    Nat.beq (clsLast c) (grpLast g) &&
    Nat.blt (clsBand c) 131072
  let okBand :=
    Nat.beq (((grpBandSc g) >>> (128 * lane)) &&& 0xffffffffffffffff) (Nat.shiftLeft (clsBand c) 20)
  let okRes :=
    Nat.beq (laneQ g lane) q &&
    Nat.beq (laneOff g lane) (clsQOff c) &&
    Nat.blt k (qLanes q) &&
    Nat.beq (laneRes q k) a
  okBasic && okBand && okRes

theorem clsMetaAll_ok : natEvery clsMetaCheck 924 0 = true := by decide +kernel

def bandScBoundCheck (g : ℕ) : Bool :=
  natEvery (fun j => Nat.blt (((grpBandSc g) >>> (128 * j)) &&& 0xffffffffffffffff) (Nat.shiftLeft 1 38)) (grpLen g) 0 &&
  natEvery (fun j => Nat.beq (((grpBandSc g) >>> (128 * j + 64)) &&& 0xffffffffffffffff) 0) (grpLen g) 0 &&
  Nat.blt (grpBandSc g) (Nat.shiftLeft 1 (Nat.mul 128 (grpLen g)))

theorem bandScBound_ok : natEvery bandScBoundCheck 6 0 = true := by decide +kernel

theorem packW_sub_lane {L w : ℕ} {a b : ℕ → ℕ}
    (_ha : ∀ j < L, a j < 2 ^ w) (hb : ∀ j < L, b j ≤ a j) :
    packW w L a - packW w L b = packW w L (fun j => a j - b j) := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [packW_add]; unfold packW
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only; rw [Nat.sub_add_cancel (hb j (Finset.mem_range.mp hj))]

theorem packW_guard_sub_bit {L bpos : ℕ} {x y : ℕ → ℕ}
    (hbpos : bpos + 1 ≤ 128) (hx : ∀ j < L, x j < 2 ^ bpos) (hy : ∀ j < L, y j < 2 ^ bpos)
    (hcheck : ((packW 128 L (fun j => 2 ^ bpos + x j) - packW 128 L y) &&&
      packW 128 L (fun _ => 2 ^ bpos)) = packW 128 L (fun _ => 2 ^ bpos)) :
    ∀ j < L, y j ≤ x j := by
  have hle : ∀ j < L, y j ≤ 2 ^ bpos + x j := fun j hj => by have := hy j hj; omega
  have hltA : ∀ j < L, 2 ^ bpos + x j < 2 ^ 128 := fun j hj => by
    have := hx j hj
    have hpow : 2 ^ (bpos + 1) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) hbpos
    rw [pow_succ] at hpow; omega
  have hsub := packW_sub_lane hltA hle
  rw [hsub] at hcheck
  intro j hj
  have hbit := congrArg (fun n => n.testBit (128 * j + bpos)) hcheck
  rw [Nat.testBit_and] at hbit
  have hltD : ∀ k < L, 2 ^ bpos + x k - y k < 2 ^ 128 := fun k hk => by have := hltA k hk; omega
  have hltG : ∀ k < L, 2 ^ bpos < 2 ^ 128 := fun _ _ => Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have htb : ∀ (f : ℕ → ℕ), (∀ k < L, f k < 2 ^ 128) →
      (packW 128 L f).testBit (128 * j + bpos) = (f j).testBit bpos := by
    intro f hf
    have hget := packW_get (w := 128) (L := L) hj hf
    rw [← hget, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    have : bpos < 128 := by omega
    simp [this]
  rw [htb _ hltD, htb _ hltG, Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have hdiv : ((2 ^ bpos + x j - y j) / 2 ^ bpos) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbit; exact hbit
  have hlt2 : 2 ^ bpos + x j - y j < 2 * 2 ^ bpos := by have := hx j hj; omega
  by_contra hgt
  have hlt1 : 2 ^ bpos + x j - y j < 2 ^ bpos := by omega
  rw [Nat.div_eq_of_lt hlt1] at hdiv; simp at hdiv

theorem packW_and_allBits {L w b : ℕ} {f : ℕ → ℕ}
    (hw0 : 0 < w) (hbw : b ≤ w) (hf : ∀ j < L, f j < 2 ^ w) :
    (packW w L f &&& packW w L (fun _ => 2 ^ b - 1)) = packW w L (fun j => f j &&& (2 ^ b - 1)) := by
  have hltM : ∀ j < L, 2 ^ b - 1 < 2 ^ w := fun _ _ => by
    have h1 : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hbw
    have h2 : 0 < 2 ^ b := Nat.pow_pos (by decide : 0 < 2); omega
  have hltR : ∀ j < L, f j &&& (2 ^ b - 1) < 2 ^ w := fun j _ => by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hbw)
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hj : i / w < L
  · have htb : ∀ (g : ℕ → ℕ), (∀ k < L, g k < 2 ^ w) →
        (packW w L g).testBit i = (g (i / w)).testBit (i % w) := by
      intro g hg
      have hget := packW_get (w := w) (L := L) hj hg
      rw [← hget, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      have hltm : i % w < w := Nat.mod_lt i hw0
      rw [Nat.div_add_mod i w]; simp [hltm]
    rw [htb _ hf, htb _ hltM, htb _ hltR, Nat.testBit_and]
  · have hge : w * L ≤ i := by
      have := Nat.mul_le_mul_left w (show L ≤ i / w by omega)
      have := Nat.mul_div_le i w; omega
    have h1 : (packW w L f).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hf) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have h2 : (packW w L (fun j => f j &&& (2 ^ b - 1))).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hltR) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [h1, h2]; simp

theorem packW_mul_scalar {L w r : ℕ} {f : ℕ → ℕ} :
    packW w L f * r = packW w L (fun j => f j * r) := by
  unfold packW; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring

theorem packW_shiftLeft_lane {L w sh : ℕ} {f : ℕ → ℕ} :
    packW w L f <<< sh = packW w L (fun j => f j * 2 ^ sh) := by
  rw [Nat.shiftLeft_eq]; exact packW_mul_scalar

theorem packW_shiftRight_and_lane {L w sh b : ℕ} {f : ℕ → ℕ}
    (hw0 : 0 < w) (hsh : sh + b ≤ w) (hf : ∀ j < L, f j < 2 ^ w) :
    ((packW w L f >>> sh) &&& packW w L (fun _ => 2 ^ b - 1)) =
      packW w L (fun j => (f j >>> sh) &&& (2 ^ b - 1)) := by
  have hltM : ∀ j < L, 2 ^ b - 1 < 2 ^ w := fun _ _ => by
    have h1 : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h2 : 0 < 2 ^ b := Nat.pow_pos (by decide : 0 < 2); omega
  have hltR : ∀ j < L, (f j >>> sh) &&& (2 ^ b - 1) < 2 ^ w := fun j _ => by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hj : i / w < L
  · have htb : ∀ (g : ℕ → ℕ), (∀ k < L, g k < 2 ^ w) →
        (packW w L g).testBit i = (g (i / w)).testBit (i % w) := by
      intro g hg
      have hget := packW_get (w := w) (L := L) hj hg
      rw [← hget, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      have hltm : i % w < w := Nat.mod_lt i hw0
      rw [Nat.div_add_mod i w]; simp [hltm]
    rw [htb _ hltM, htb _ hltR, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases hmb : i % w < b
    · simp only [hmb, decide_true, Bool.and_true]
      have hget := packW_get (w := w) (L := L) hj hf
      have hltw : sh + i % w < w := by omega
      have hshi : sh + i = w * (i / w) + (sh + i % w) := by have := Nat.div_add_mod i w; omega
      rw [← hget, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, ← hshi]
      simp [hltw]
    · simp [hmb]
  · have hge : w * L ≤ i := by
      have := Nat.mul_le_mul_left w (show L ≤ i / w by omega)
      have := Nat.mul_div_le i w; omega
    have h1 : (packW w L (fun _ => 2 ^ b - 1)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hltM) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have h2 : (packW w L (fun j => (f j >>> sh) &&& (2 ^ b - 1))).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hltR) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [h1, h2]; simp

theorem packW_of_lt {L w : ℕ} {x : ℕ} (hw0 : 0 < w) (hx : x < 2 ^ (w * L)) :
    x = packW w L (fun j => (x >>> (w * j)) &&& (2 ^ w - 1)) := by
  have hlt : ∀ j < L, (x >>> (w * j)) &&& (2 ^ w - 1) < 2 ^ w := fun j _ => by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hj : i / w < L
  · have hget := packW_get (w := w) (L := L) hj hlt
    have htb : (packW w L (fun j => (x >>> (w * j)) &&& (2 ^ w - 1))).testBit i =
        (((x >>> (w * (i / w))) &&& (2 ^ w - 1))).testBit (i % w) := by
      rw [← hget, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      have hltm : i % w < w := Nat.mod_lt i hw0
      rw [Nat.div_add_mod i w]; simp [hltm]
    rw [htb, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    have hltm : i % w < w := Nat.mod_lt i hw0
    rw [Nat.div_add_mod i w]; simp [hltm]
  · have hge : w * L ≤ i := by
      have := Nat.mul_le_mul_left w (show L ≤ i / w by omega)
      have := Nat.mul_div_le i w; omega
    have h1 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have h2 : (packW w L (fun j => (x >>> (w * j)) &&& (2 ^ w - 1))).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hlt) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [h1, h2]

theorem repK_and_allBits_eq_packW {d w L v : ℕ} (hw0 : 0 < w) (hLd : L ≤ 2 ^ d) (hv : v < 2 ^ w) :
    (repK d v w &&& (2 ^ (w * L) - 1)) = packW w L (fun _ => v) := by
  have hlt : ∀ j < L, v < 2 ^ w := fun _ _ => hv
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hj : i / w < L
  · have hlti : i < w * L := by
      have h1 : i / w + 1 ≤ L := by omega
      have h2 := Nat.mul_le_mul_left w h1
      have h3 := Nat.div_add_mod i w
      have h4 := Nat.mod_lt i hw0
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    have hget := packW_get (w := w) (L := L) hj hlt
    have htb : (packW w L (fun _ => v)).testBit i = v.testBit (i % w) := by
      have h1 : (packW w L (fun _ => v)).testBit i =
          ((packW w L (fun _ => v) >>> (w * (i / w))) &&& (2 ^ w - 1)).testBit (i % w) := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        have hltm : i % w < w := Nat.mod_lt i hw0
        rw [Nat.div_add_mod i w]; simp [hltm]
      rw [h1, hget]
    rw [htb]
    simp only [hlti, decide_true, Bool.and_true]
    have hiff : (repK d v w).testBit i = true ↔ v.testBit (i % w) = true := by
      rw [testBit_repK]
      constructor
      · rintro ⟨t, _, hle, hbit⟩
        have hlt_diff : i - w * t < w := by
          by_contra hge
          have hfalse : v.testBit (i - w * t) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          rw [hfalse] at hbit; exact Bool.noConfusion hbit
        have ht : t = i / w := (Nat.div_eq_of_lt_le (Nat.mul_comm w t ▸ hle) (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t]; omega)).symm
        subst ht; have : i - w * (i / w) = i % w := by have := Nat.div_add_mod i w; omega
        rwa [this] at hbit
      · intro hbit
        refine ⟨i / w, lt_of_lt_of_le hj hLd, Nat.mul_div_le i w, ?_⟩
        have : i - w * (i / w) = i % w := by have := Nat.div_add_mod i w; omega
        rwa [this]
    cases hb : v.testBit (i % w)
    · cases hr : (repK d v w).testBit i
      · rfl
      · exact absurd (hiff.mp hr) (by rw [hb]; decide)
    · exact hiff.mpr hb
  · have hge : w * L ≤ i := by
      have := Nat.mul_le_mul_left w (show L ≤ i / w by omega)
      have := Nat.mul_div_le i w; omega
    have hnot : ¬ (i < w * L) := by omega
    have hf : (packW w L (fun _ => v)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hlt) (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [hf]; simp [hnot]

theorem packW_and_repK_eq {d w L b : ℕ} {f : ℕ → ℕ}
    (hw0 : 0 < w) (hbw : b ≤ w) (hLd : L ≤ 2 ^ d) (hf : ∀ j < L, f j < 2 ^ w) :
    (packW w L f &&& repK d (2 ^ b - 1) w) = packW w L (fun j => f j &&& (2 ^ b - 1)) := by
  have h1 : (packW w L f &&& (2 ^ (w * L) - 1)) = packW w L f := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (packW_lt hf)]
  have hv : 2 ^ b - 1 < 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hbw
    have := Nat.pow_pos (a := 2) (n := b) (by decide : 0 < 2); omega
  calc (packW w L f &&& repK d (2 ^ b - 1) w)
      = ((packW w L f &&& (2 ^ (w * L) - 1)) &&& repK d (2 ^ b - 1) w) := by rw [h1]
    _ = (packW w L f &&& (repK d (2 ^ b - 1) w &&& (2 ^ (w * L) - 1))) := by
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
        cases (packW w L f).testBit i <;> cases (2 ^ (w * L) - 1).testBit i <;> cases (repK d (2 ^ b - 1) w).testBit i <;> rfl
    _ = (packW w L f &&& packW w L (fun _ => 2 ^ b - 1)) := by rw [repK_and_allBits_eq_packW hw0 hLd hv]
    _ = packW w L (fun j => f j &&& (2 ^ b - 1)) := packW_and_allBits hw0 hbw hf

theorem packW_shiftRight_and_repK_eq {d w L sh b : ℕ} {f : ℕ → ℕ}
    (hw0 : 0 < w) (hsh : sh + b ≤ w) (hLd : L ≤ 2 ^ d) (hf : ∀ j < L, f j < 2 ^ w) :
    ((packW w L f >>> sh) &&& repK d (2 ^ b - 1) w) = packW w L (fun j => (f j >>> sh) &&& (2 ^ b - 1)) := by
  have hlt_sh : (packW w L f >>> sh) < 2 ^ (w * L) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (packW_lt hf)
  have h1 : ((packW w L f >>> sh) &&& (2 ^ (w * L) - 1)) = (packW w L f >>> sh) := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_sh]
  have hv : 2 ^ b - 1 < 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ w)
    have := Nat.pow_pos (a := 2) (n := b) (by decide : 0 < 2); omega
  calc ((packW w L f >>> sh) &&& repK d (2 ^ b - 1) w)
      = (((packW w L f >>> sh) &&& (2 ^ (w * L) - 1)) &&& repK d (2 ^ b - 1) w) := by rw [h1]
    _ = ((packW w L f >>> sh) &&& (repK d (2 ^ b - 1) w &&& (2 ^ (w * L) - 1))) := by
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
        cases (packW w L f >>> sh).testBit i <;> cases (2 ^ (w * L) - 1).testBit i <;> cases (repK d (2 ^ b - 1) w).testBit i <;> rfl
    _ = ((packW w L f >>> sh) &&& packW w L (fun _ => 2 ^ b - 1)) := by rw [repK_and_allBits_eq_packW hw0 hLd hv]
    _ = packW w L (fun j => (f j >>> sh) &&& (2 ^ b - 1)) := packW_shiftRight_and_lane hw0 hsh hf

/-! ### Cached Spline Segment + O(1) SIMD Band Check -/

structure SplCache where
  s : ℕ
  y0 : ℕ
  dy : ℕ

def SplCacheOK (g : ℕ) (sc : SplCache) : Prop :=
  let L := grpLen g
  let spl := grpSpline g
  let fy0 : ℕ → ℕ := fun j => (spl >>> (32 * (L * sc.s + j))) &&& (2 ^ 32 - 1)
  let fy1 : ℕ → ℕ := fun j => (spl >>> (32 * (L * (sc.s + 1) + j))) &&& (2 ^ 32 - 1)
  sc.s = 999999 ∨
  (sc.y0 = packW 128 L fy0 ∧
   sc.dy = packW 128 L (fun j => fy1 j - fy0 j) ∧
   (∀ j < L, fy1 j < 2 ^ 30) ∧
   (∀ j < L, fy0 j ≤ fy1 j))

noncomputable def refreshSpl (spL : List (ℕ × ℕ × ℕ)) (m30 : ℕ)
    (L spl mask32L guard32 s : ℕ) (sc : SplCache) : Option SplCache :=
  if Nat.beq s sc.s then some sc
  else
    let bOff := Nat.mul 32 (Nat.mul L s)
    forceNat (Nat.land (Nat.shiftRight spl bOff) mask32L) fun y0_32 =>
    forceNat (Nat.land (Nat.shiftRight spl (Nat.add bOff (Nat.mul 32 L))) mask32L) fun y1_32 =>
    forceNat (spreadList spL y0_32) fun y0 =>
    forceNat (spreadList spL y1_32) fun y1 =>
    if Nat.beq (Nat.land y1 m30) y1 then
      forceNat (Nat.sub (Nat.add guard32 y1) y0) fun dyG =>
      if Nat.beq (Nat.land dyG guard32) guard32 then
        forceNat (Nat.sub dyG guard32) fun dy =>
          some ⟨s, y0, dy⟩
      else none
    else none

theorem refreshSpl_sound {g d s : ℕ} {sc sc' : SplCache}
    (hLd : grpLen g ≤ 2 ^ d) (hd8 : d ≤ 8) (_hs : s < 999999)
    (hOK : SplCacheOK g sc)
    (hres : refreshSpl (mkSpreadList 32 128 d d) (repK 8 (allBits 30) 128)
      (grpLen g) (grpSpline g) (allBits (32 * grpLen g))
      (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen g))) s sc = some sc') :
    SplCacheOK g sc' ∧ sc'.s = s := by
  set L := grpLen g
  set spl := grpSpline g
  have hL256 : L ≤ 2 ^ 8 := le_trans hLd (Nat.pow_le_pow_right (by decide : 0 < 2) hd8)
  have hall : ∀ n, allBits n = 2 ^ n - 1 := fun n => by
    unfold allBits; rw [show Nat.shiftLeft 1 n = 1 <<< n from rfl, Nat.shiftLeft_eq, Nat.one_mul]; rfl
  have hsh32 : Nat.shiftLeft 1 32 = 2 ^ 32 := by
    rw [show Nat.shiftLeft 1 32 = 1 <<< 32 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  unfold refreshSpl at hres
  cases heq : Nat.beq s sc.s with
  | true =>
    rw [heq] at hres; simp only [ite_true, Option.some.injEq] at hres
    subst hres
    exact ⟨hOK, (Nat.eq_of_beq_eq_true heq).symm⟩
  | false =>
    rw [heq] at hres; simp only [Bool.false_eq_true, ite_false, forceNat_eq] at hres
    have hg32_eq : Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * L)) = packW 128 L (fun _ => 2 ^ 32) := by
      change (repK 8 (Nat.shiftLeft 1 32) 128 &&& allBits (128 * L)) = _
      rw [hsh32, hall]; exact repK_and_allBits_eq_packW (by decide) hL256 (by norm_num)
    let fy0 : ℕ → ℕ := fun j => (spl >>> (32 * (L * s + j))) &&& (2 ^ 32 - 1)
    let fy1 : ℕ → ℕ := fun j => (spl >>> (32 * (L * (s + 1) + j))) &&& (2 ^ 32 - 1)
    have hfy0_lt : ∀ j < L, fy0 j < 2 ^ 32 := fun j _ => by
      dsimp only [fy0]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    have hfy1_lt : ∀ j < L, fy1 j < 2 ^ 32 := fun j _ => by
      dsimp only [fy1]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    have hslice_pack : ∀ off, ((spl >>> off) &&& (2 ^ (32 * L) - 1)) =
        packW 32 L (fun j => (spl >>> (off + 32 * j)) &&& (2 ^ 32 - 1)) := by
      intro off
      have hlt : ((spl >>> off) &&& (2 ^ (32 * L) - 1)) < 2 ^ (32 * L) := by
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
      rw [packW_of_lt (w := 32) (L := L) (by decide) hlt]
      unfold packW; refine Finset.sum_congr rfl fun j hj => ?_
      have hjL := Finset.mem_range.mp hj
      refine congrArg (· * _) ?_
      apply Nat.eq_of_testBit_eq; intro i
      dsimp only
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < 32
      · have hlt32L : 32 * j + i < 32 * L := by omega
        simp [hi, hlt32L, show off + (32 * j + i) = off + 32 * j + i by omega]
      · simp [hi]
    have hy0_128 : spreadList (mkSpreadList 32 128 d d)
        (Nat.land (Nat.shiftRight spl (Nat.mul 32 (Nat.mul L s))) (allBits (32 * L))) = packW 128 L fy0 := by
      change spreadList (mkSpreadList 32 128 d d) ((spl >>> (32 * (L * s))) &&& allBits (32 * L)) = _
      rw [hall, hslice_pack]
      have h1 : packW 32 L (fun j => (spl >>> (32 * (L * s) + 32 * j)) &&& (2 ^ 32 - 1)) = packW 32 L fy0 := by
        unfold packW; refine Finset.sum_congr rfl fun j _ => by
          dsimp only [fy0]; rw [show 32 * (L * s) + 32 * j = 32 * (L * s + j) by ring]
      rw [h1]; exact spreadList_packW (by decide) (by decide) hLd hfy0_lt
    have hy1_128 : spreadList (mkSpreadList 32 128 d d)
        (Nat.land (Nat.shiftRight spl (Nat.add (Nat.mul 32 (Nat.mul L s)) (Nat.mul 32 L))) (allBits (32 * L))) = packW 128 L fy1 := by
      change spreadList (mkSpreadList 32 128 d d) ((spl >>> (32 * (L * s) + 32 * L)) &&& allBits (32 * L)) = _
      rw [hall, hslice_pack]
      have h1 : packW 32 L (fun j => (spl >>> (32 * (L * s) + 32 * L + 32 * j)) &&& (2 ^ 32 - 1)) = packW 32 L fy1 := by
        unfold packW; refine Finset.sum_congr rfl fun j _ => by
          dsimp only [fy1]; rw [show 32 * (L * s) + 32 * L + 32 * j = 32 * (L * (s + 1) + j) by ring]
      rw [h1]; exact spreadList_packW (by decide) (by decide) hLd hfy1_lt
    rw [hy0_128, hy1_128, hg32_eq] at hres
    cases h30 : Nat.beq (Nat.land (packW 128 L fy1) (repK 8 (allBits 30) 128)) (packW 128 L fy1) with
    | false => rw [h30] at hres; simp at hres
    | true =>
      rw [h30] at hres; simp only [ite_true] at hres
      have hfy1_30 : ∀ j < L, fy1 j < 2 ^ 30 := by
        have hEq := Nat.eq_of_beq_eq_true h30
        have hlt128 : ∀ j < L, fy1 j < 2 ^ 128 := fun j hj =>
          lt_of_lt_of_le (hfy1_lt j hj) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))
        rw [show Nat.land (packW 128 L fy1) (repK 8 (allBits 30) 128) =
            packW 128 L fy1 &&& repK 8 (2 ^ 30 - 1) 128 by rw [hall]; rfl,
          packW_and_repK_eq (by decide) (by decide) hL256 hlt128] at hEq
        intro j hj
        have hltA : ∀ k < L, fy1 k &&& (2 ^ 30 - 1) < 2 ^ 128 := fun k _ => by
          rw [Nat.and_two_pow_sub_one_eq_mod]
          exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)
        have hget := congrArg (fun n => (n >>> (128 * j)) &&& (2 ^ 128 - 1)) hEq
        rw [packW_get hj hltA, packW_get hj hlt128] at hget
        rw [← hget, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by norm_num)
      cases hmono : Nat.beq (Nat.land (Nat.sub (Nat.add (packW 128 L fun _ => 2 ^ 32) (packW 128 L fy1)) (packW 128 L fy0))
          (packW 128 L fun _ => 2 ^ 32)) (packW 128 L fun _ => 2 ^ 32) with
      | false => rw [hmono] at hres; simp at hres
      | true =>
        rw [hmono] at hres; simp only [ite_true, Option.some.injEq] at hres
        have hadd32 : Nat.add (packW 128 L fun _ => 2 ^ 32) (packW 128 L fy1) =
            packW 128 L (fun j => 2 ^ 32 + fy1 j) := packW_add 128 L _ _
        have hle_y01 : ∀ j < L, fy0 j ≤ fy1 j := by
          have hEq := Nat.eq_of_beq_eq_true hmono
          rw [hadd32] at hEq
          exact packW_guard_sub_bit (bpos := 32) (by decide) hfy1_lt hfy0_lt hEq
        have hdyG : Nat.sub (Nat.add (packW 128 L fun _ => 2 ^ 32) (packW 128 L fy1)) (packW 128 L fy0) =
            packW 128 L (fun j => 2 ^ 32 + (fy1 j - fy0 j)) := by
          rw [hadd32]
          have hltA : ∀ j < L, 2 ^ 32 + fy1 j < 2 ^ 128 := fun j hj => by
            have := hfy1_lt j hj
            have : 2 ^ 32 + 2 ^ 32 < 2 ^ 128 := by norm_num
            omega
          have hle' : ∀ j < L, fy0 j ≤ 2 ^ 32 + fy1 j := fun j hj => by have := hle_y01 j hj; omega
          change packW 128 L (fun j => 2 ^ 32 + fy1 j) - packW 128 L fy0 = _
          rw [packW_sub_lane hltA hle']
          unfold packW; refine Finset.sum_congr rfl fun j hj => ?_
          refine congrArg (· * _) ?_
          dsimp only; have := hle_y01 j (Finset.mem_range.mp hj); omega
        have hdy : Nat.sub (packW 128 L (fun j => 2 ^ 32 + (fy1 j - fy0 j))) (packW 128 L fun _ => 2 ^ 32) =
            packW 128 L (fun j => fy1 j - fy0 j) := by
          have hltA : ∀ j < L, 2 ^ 32 + (fy1 j - fy0 j) < 2 ^ 128 := fun j hj => by
            have := hfy1_lt j hj
            have : 2 ^ 32 + 2 ^ 32 < 2 ^ 128 := by norm_num
            omega
          change packW 128 L (fun j => 2 ^ 32 + (fy1 j - fy0 j)) - packW 128 L (fun _ => 2 ^ 32) = _
          rw [packW_sub_lane hltA (fun j _ => by omega)]
          unfold packW; refine Finset.sum_congr rfl fun j _ => by simp
        rw [hdyG, hdy] at hres
        subst hres
        exact ⟨Or.inr ⟨rfl, rfl, hfy1_30, hle_y01⟩, rfl⟩

noncomputable def bandCheckCached (m32 m64 sh guard63 bandSc P y0 dy r : ℕ) : Bool :=
  forceNat (Nat.add y0 (Nat.land (Nat.shiftRight (Nat.mul dy r) sh) m32)) fun ctr =>
  forceNat (Nat.shiftLeft ctr 32) fun ctrSc =>
  forceNat (Nat.land P m64) fun lo =>
  forceNat (Nat.land (Nat.shiftRight P 64) m64) fun d =>
  forceNat (Nat.add lo d) fun hi =>
  let ok1 := Nat.beq (Nat.land (Nat.sub (Nat.add guard63 (Nat.add lo bandSc)) ctrSc) guard63) guard63
  let ok2 := Nat.beq (Nat.land (Nat.sub (Nat.add guard63 (Nat.add ctrSc bandSc)) hi) guard63) guard63
  ok1 && ok2

theorem bandCheckCached_sound {g d S P ki : ℕ} {sc : SplCache}
    (hg : g < 6) (hS : S ≤ nBlk * blockLen) (hLd : grpLen g ≤ 2 ^ d) (hd8 : d ≤ 8)
    (hG : GrpState g S P)
    (hSC : SplCacheOK g sc) (hs_eq : sc.s = ki >>> grpShSeg g) (hs_lt : sc.s < 999999)
    (hok : bandCheckCached (repK d 0xffffffff 128) (repK d 0xffffffffffffffff 128)
      (grpShSeg g) (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen g)))
      (grpBandSc g) P sc.y0 sc.dy (Nat.land ki (Nat.sub (Nat.shiftLeft 1 (grpShSeg g)) 1)) = true) :
    ∀ c < 924, clsGrp c = g →
      let s := ∑ k ∈ residuePrefix (clsQ c) (3 * S) (clsA c), roughWeight k
      ((ctrVal c ki : ℝ) - (clsBand c : ℝ)) ≤ s ∧ s ≤ ((ctrVal c ki : ℝ) + (clsBand c : ℝ)) := by
  set L := grpLen g
  set sh := grpShSeg g
  set spl := grpSpline g
  set s := ki >>> sh
  set r := ki &&& ((1 <<< sh) - 1)
  have hL256 : L ≤ 2 ^ 8 := le_trans hLd (Nat.pow_le_pow_right (by decide : 0 < 2) hd8)
  have hsh9 : sh ≤ 9 := (by decide : ∀ g < 6, grpShSeg g ≤ 9) g hg
  have hr_lt : r < 2 ^ sh := by
    dsimp [r]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have hall : ∀ n, allBits n = 2 ^ n - 1 := fun n => by
    unfold allBits; rw [show Nat.shiftLeft 1 n = 1 <<< n from rfl, Nat.shiftLeft_eq, Nat.one_mul]; rfl
  have hm32c : (0xffffffff : ℕ) = 2 ^ 32 - 1 := by norm_num
  have hm64c : (0xffffffffffffffff : ℕ) = 2 ^ 64 - 1 := by norm_num
  have hsh63 : Nat.shiftLeft 1 63 = 2 ^ 63 := by
    rw [show Nat.shiftLeft 1 63 = 1 <<< 63 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  have hg63_eq : Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * L)) = packW 128 L (fun _ => 2 ^ 63) := by
    change (repK 8 (Nat.shiftLeft 1 63) 128 &&& allBits (128 * L)) = _
    rw [hsh63, hall]; exact repK_and_allBits_eq_packW (by decide) hL256 (by norm_num)
  have hSC' := hSC.resolve_left (by omega)
  obtain ⟨hy0_eq, hdy_eq, hfy1_30, hle_y01⟩ := hSC'
  rw [hs_eq] at hy0_eq hdy_eq hfy1_30 hle_y01
  let fy0 : ℕ → ℕ := fun j => (spl >>> (32 * (L * s + j))) &&& (2 ^ 32 - 1)
  let fy1 : ℕ → ℕ := fun j => (spl >>> (32 * (L * (s + 1) + j))) &&& (2 ^ 32 - 1)
  have hfy1_30' : ∀ j < L, fy1 j < 2 ^ 30 := hfy1_30
  have hle_y01' : ∀ j < L, fy0 j ≤ fy1 j := hle_y01
  let fctr : ℕ → ℕ := fun j => fy0 j + (((fy1 j - fy0 j) * r) >>> sh)
  have hfctr_lt30 : ∀ j < L, fctr j < 2 ^ 30 := by
    intro j hj
    have h1 := hfy1_30' j hj
    have h01 := hle_y01' j hj
    have hdiv : ((fy1 j - fy0 j) * r) >>> sh ≤ fy1 j - fy0 j := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_of_le_mul (Nat.mul_comm (fy1 j - fy0 j) (2 ^ sh) ▸ Nat.mul_le_mul_left _ (le_of_lt hr_lt))
    dsimp only [fctr]; omega
  have hdy_r_lt : ∀ j < L, (fy1 j - fy0 j) * r < 2 ^ 128 := fun j hj => by
    have h1 := hfy1_30' j hj
    have hdy_lt : fy1 j - fy0 j < 2 ^ 30 := by omega
    have hr2 : r < 2 ^ 9 := lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hsh9)
    calc (fy1 j - fy0 j) * r ≤ 2 ^ 30 * 2 ^ 9 := Nat.mul_le_mul hdy_lt.le hr2.le
      _ < 2 ^ 128 := by norm_num
  unfold bandCheckCached at hok
  simp only [forceNat_eq] at hok
  rw [hy0_eq, hdy_eq, hg63_eq] at hok
  have hctr_eq : Nat.add (packW 128 L fy0)
      (Nat.land (Nat.shiftRight (Nat.mul (packW 128 L (fun j => fy1 j - fy0 j)) (Nat.land ki (Nat.sub (Nat.shiftLeft 1 sh) 1))) sh)
        (repK d 0xffffffff 128)) = packW 128 L fctr := by
    change packW 128 L fy0 + (((packW 128 L (fun j => fy1 j - fy0 j) * r) >>> sh) &&& repK d 0xffffffff 128) = _
    rw [packW_mul_scalar, hm32c, packW_shiftRight_and_repK_eq (by decide) (by omega) hLd hdy_r_lt, packW_add]
    unfold packW; refine Finset.sum_congr rfl fun j hj => ?_
    have hjL := Finset.mem_range.mp hj
    have hdiv_lt : ((fy1 j - fy0 j) * r) >>> sh < 2 ^ 32 := by
      have h1 := hfy1_30' j hjL
      rw [Nat.shiftRight_eq_div_pow]
      have hle := Nat.div_le_of_le_mul (Nat.mul_comm (fy1 j - fy0 j) (2 ^ sh) ▸ Nat.mul_le_mul_left (fy1 j - fy0 j) (le_of_lt hr_lt))
      have : 2 ^ 30 < 2 ^ 32 := by norm_num
      omega
    dsimp only [fctr]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdiv_lt]
  have hctrSc_eq : Nat.shiftLeft (packW 128 L fctr) 32 = packW 128 L (fun j => fctr j * 2 ^ 32) := by
    rw [show Nat.shiftLeft (packW 128 L fctr) 32 = packW 128 L fctr <<< 32 from rfl, packW_shiftLeft_lane]
  have hP_pack : P = packW 128 L (fun j => laneLo64 P j + laneD64 P j * 2 ^ 64) := by
    conv_lhs => rw [packW_of_lt (w := 128) (L := L) (by decide) hG.1]
    unfold packW; refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (· * _) ?_
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only; unfold laneLo64 laneD64
    rw [Nat.add_comm, Nat.mul_comm _ (2 ^ 64),
      Nat.testBit_two_pow_mul_add _ (by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num))]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases h64 : i < 64
    · have h128 : i < 128 := by omega
      simp [h64, h128]
    · have hiff : decide (i - 64 < 64) = decide (i < 128) := by
        by_cases h128 : i < 128
        · have hlt : i - 64 < 64 := by omega
          simp [h128, hlt]
        · have hge : ¬ (i - 64 < 64) := by omega
          simp [h128, hge]
      rw [hiff, show 128 * j + 64 + (i - 64) = 128 * j + i by omega]; simp [h64]
  have hP_lane_lt : ∀ j < L, laneLo64 P j + laneD64 P j * 2 ^ 64 < 2 ^ 128 := fun j _ => by
    have hlo : laneLo64 P j < 2 ^ 64 := by
      unfold laneLo64; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    have hd : laneD64 P j < 2 ^ 64 := by
      unfold laneD64; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    have hmul : laneD64 P j * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    have htot : 2 ^ 64 + (2 ^ 64 - 1) * 2 ^ 64 = 2 ^ 128 := by norm_num
    omega
  have hlo_eq : Nat.land P (repK d 0xffffffffffffffff 128) = packW 128 L (fun j => laneLo64 P j) := by
    change (P &&& repK d 0xffffffffffffffff 128) = _
    conv_lhs => rw [hP_pack]
    rw [hm64c, packW_and_repK_eq (by decide) (by decide) hLd hP_lane_lt]
    unfold packW; refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (· * _) ?_
    have hlo : laneLo64 P j < 2 ^ 64 := by
      unfold laneLo64; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    dsimp only
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm _ (2 ^ 64), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hd_eq : Nat.land (Nat.shiftRight P 64) (repK d 0xffffffffffffffff 128) = packW 128 L (fun j => laneD64 P j) := by
    change ((P >>> 64) &&& repK d 0xffffffffffffffff 128) = _
    conv_lhs => rw [hP_pack]
    rw [hm64c, packW_shiftRight_and_repK_eq (by decide) (by decide) hLd hP_lane_lt]
    unfold packW; refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (· * _) ?_
    have hlo : laneLo64 P j < 2 ^ 64 := by
      unfold laneLo64; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    have hd : laneD64 P j < 2 ^ 64 := by
      unfold laneD64; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 64),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd]
  have hbsc_ok := natEvery_cover bandScBoundCheck 6 0 bandScBound_ok g (Nat.zero_le _) (by omega)
  unfold bandScBoundCheck at hbsc_ok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hbsc_ok
  obtain ⟨⟨hbsc_lt38, hbsc_hi0⟩, hbsc_lt⟩ := hbsc_ok
  have hbsc_lt' : grpBandSc g < 2 ^ (128 * L) := by
    rwa [show Nat.shiftLeft 1 (Nat.mul 128 L) = 2 ^ (128 * L) by
      rw [show Nat.shiftLeft 1 (Nat.mul 128 L) = 1 <<< (128 * L) from rfl, Nat.shiftLeft_eq, Nat.one_mul]] at hbsc_lt
  let fbsc : ℕ → ℕ := fun j => ((grpBandSc g) >>> (128 * j)) &&& (2 ^ 64 - 1)
  have hfbsc_lt38 : ∀ j < L, fbsc j < 2 ^ 38 := by
    intro j hj
    have h1 := natEvery_cover _ L 0 hbsc_lt38 j (Nat.zero_le _) (by omega)
    dsimp only at h1; rw [Nat.blt_eq] at h1
    rw [show Nat.shiftLeft 1 38 = 2 ^ 38 by
      rw [show Nat.shiftLeft 1 38 = 1 <<< 38 from rfl, Nat.shiftLeft_eq, Nat.one_mul]] at h1
    dsimp only [fbsc]; rwa [← hm64c]
  have hbsc_pack : grpBandSc g = packW 128 L fbsc := by
    conv_lhs => rw [packW_of_lt (w := 128) (L := L) (by decide) hbsc_lt']
    unfold packW; refine Finset.sum_congr rfl fun j hj => ?_
    refine congrArg (· * _) ?_
    have hjL := Finset.mem_range.mp hj
    have hhi0 := natEvery_cover _ L 0 hbsc_hi0 j (Nat.zero_le _) (by omega)
    dsimp only at hhi0; rw [Nat.beq_eq] at hhi0
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [fbsc]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases h64 : i < 64
    · have h128 : i < 128 := by omega
      simp [h64, h128]
    · simp only [h64, decide_false, Bool.and_false]
      by_cases h128 : i < 128
      · simp only [h128, decide_true, Bool.and_true]
        have hbit := congrArg (fun n => n.testBit (i - 64)) hhi0
        rw [Nat.testBit_and, Nat.testBit_shiftRight, hm64c, Nat.testBit_two_pow_sub_one,
          Nat.zero_testBit] at hbit
        have hlt64 : i - 64 < 64 := by omega
        simp only [hlt64, decide_true, Bool.and_true, show 128 * j + 64 + (i - 64) = 128 * j + i by omega] at hbit
        exact hbit
      · simp [h128]
  rw [hctr_eq, hctrSc_eq, hlo_eq, hd_eq, hbsc_pack] at hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨hok1, hok2⟩ := hok
  have hSbound : 2 ^ 25 * S < 2 ^ 61 :=
    calc 2 ^ 25 * S ≤ 2 ^ 25 * (31792 * 1048576) := Nat.mul_le_mul_left _ hS
      _ < 2 ^ 61 := by norm_num
  have hlo_lt61 : ∀ j < L, laneLo64 P j < 2 ^ 61 := fun j hj => lt_of_le_of_lt (hG.2.1 j hj).1 hSbound
  have hd_lt61 : ∀ j < L, laneD64 P j < 2 ^ 61 := fun j hj => lt_of_le_of_lt (hG.2.1 j hj).2 hSbound
  have hloB_lt63 : ∀ j < L, laneLo64 P j + fbsc j < 2 ^ 63 := fun j hj =>
    calc laneLo64 P j + fbsc j ≤ 2 ^ 61 + 2 ^ 38 := Nat.add_le_add (hlo_lt61 j hj).le (hfbsc_lt38 j hj).le
      _ < 2 ^ 63 := by norm_num
  have hctrSc_lt63 : ∀ j < L, fctr j * 2 ^ 32 < 2 ^ 63 := fun j hj =>
    calc fctr j * 2 ^ 32 ≤ 2 ^ 30 * 2 ^ 32 := Nat.mul_le_mul_right _ (hfctr_lt30 j hj).le
      _ < 2 ^ 63 := by norm_num
  have hctrB_lt63 : ∀ j < L, fctr j * 2 ^ 32 + fbsc j < 2 ^ 63 := fun j hj =>
    calc fctr j * 2 ^ 32 + fbsc j
        ≤ 2 ^ 30 * 2 ^ 32 + 2 ^ 38 := Nat.add_le_add (Nat.mul_le_mul_right _ (hfctr_lt30 j hj).le) (hfbsc_lt38 j hj).le
      _ < 2 ^ 63 := by norm_num
  have hhi_lt63 : ∀ j < L, laneLo64 P j + laneD64 P j < 2 ^ 63 := fun j hj =>
    calc laneLo64 P j + laneD64 P j ≤ 2 ^ 61 + 2 ^ 61 := Nat.add_le_add (hlo_lt61 j hj).le (hd_lt61 j hj).le
      _ < 2 ^ 63 := by norm_num
  have hineq1 : ∀ j < L, fctr j * 2 ^ 32 ≤ laneLo64 P j + fbsc j := by
    have h1 : Nat.add (packW 128 L fun _ => 2 ^ 63) (Nat.add (packW 128 L fun j => laneLo64 P j) (packW 128 L fbsc)) =
        packW 128 L (fun j => 2 ^ 63 + (laneLo64 P j + fbsc j)) := by
      change packW 128 L (fun _ => 2 ^ 63) + (packW 128 L (fun j => laneLo64 P j) + packW 128 L fbsc) = _
      rw [packW_add, packW_add]
    rw [h1] at hok1
    change ((packW 128 L (fun j => 2 ^ 63 + (laneLo64 P j + fbsc j)) - packW 128 L (fun j => fctr j * 2 ^ 32)) &&&
      packW 128 L (fun _ => 2 ^ 63)) = packW 128 L (fun _ => 2 ^ 63) at hok1
    exact packW_guard_sub_bit (bpos := 63) (by decide) hloB_lt63 hctrSc_lt63 hok1
  have hineq2 : ∀ j < L, laneLo64 P j + laneD64 P j ≤ fctr j * 2 ^ 32 + fbsc j := by
    have h1 : Nat.add (packW 128 L fun _ => 2 ^ 63) (Nat.add (packW 128 L fun j => fctr j * 2 ^ 32) (packW 128 L fbsc)) =
        packW 128 L (fun j => 2 ^ 63 + (fctr j * 2 ^ 32 + fbsc j)) := by
      change packW 128 L (fun _ => 2 ^ 63) + (packW 128 L (fun j => fctr j * 2 ^ 32) + packW 128 L fbsc) = _
      rw [packW_add, packW_add]
    have h2 : Nat.add (packW 128 L fun j => laneLo64 P j) (packW 128 L fun j => laneD64 P j) =
        packW 128 L (fun j => laneLo64 P j + laneD64 P j) := packW_add 128 L _ _
    rw [h1, h2] at hok2
    change ((packW 128 L (fun j => 2 ^ 63 + (fctr j * 2 ^ 32 + fbsc j)) - packW 128 L (fun j => laneLo64 P j + laneD64 P j)) &&&
      packW 128 L (fun _ => 2 ^ 63)) = packW 128 L (fun _ => 2 ^ 63) at hok2
    exact packW_guard_sub_bit (bpos := 63) (by decide) hctrB_lt63 hhi_lt63 hok2
  intro c hc hcg
  have hmeta := natEvery_cover clsMetaCheck 924 0 clsMetaAll_ok c (Nat.zero_le _) (by omega)
  unfold clsMetaCheck at hmeta
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hlane_lt⟩, hsh_eq⟩, _⟩, _⟩, _⟩, _⟩, hband_eq⟩, _⟩ := hmeta
  rw [hcg] at hlane_lt hsh_eq hband_eq
  have hlaneL : clsLane c < L := hlane_lt
  have hfbsc_c : fbsc (clsLane c) = clsBand c * 2 ^ 20 := by
    dsimp only [fbsc]; rw [← hm64c, hband_eq, show Nat.shiftLeft (clsBand c) 20 = clsBand c <<< 20 from rfl, Nat.shiftLeft_eq]
  have hfctr_c : fctr (clsLane c) = ctrOf c ki := by
    unfold ctrOf; rw [hcg, hsh_eq]; dsimp only [fctr, fy0, fy1, s, r, L, sh, spl]; rw [hm32c]
  have hlo_b := hineq1 (clsLane c) hlaneL
  have hhi_b := hineq2 (clsLane c) hlaneL
  rw [hfctr_c, hfbsc_c] at hlo_b hhi_b
  have hH := hG.2.2 c hc hcg
  unfold Holds at hH; dsimp only at hH ⊢
  have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have hct : ((ctrOf c ki * 2 ^ 32 : ℕ) : ℝ) = (ctrVal c ki : ℝ) * (2 ^ 20 : ℝ) := by
    unfold ctrVal; push_cast; ring
  have hbscR : ((clsBand c * 2 ^ 20 : ℕ) : ℝ) = (clsBand c : ℝ) * (2 ^ 20 : ℝ) := by
    push_cast; ring
  have hloR : (ctrVal c ki : ℝ) * (2 ^ 20 : ℝ) ≤ (laneLo64 P (clsLane c) : ℝ) + (clsBand c : ℝ) * (2 ^ 20 : ℝ) := by
    have h : ((ctrOf c ki * 2 ^ 32 : ℕ) : ℝ) ≤ ((laneLo64 P (clsLane c) + clsBand c * 2 ^ 20 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlo_b
    rw [Nat.cast_add, hct, hbscR] at h; exact h
  have hhiR : (laneLo64 P (clsLane c) : ℝ) + (laneD64 P (clsLane c) : ℝ) ≤
      (ctrVal c ki : ℝ) * (2 ^ 20 : ℝ) + (clsBand c : ℝ) * (2 ^ 20 : ℝ) := by
    have h : ((laneLo64 P (clsLane c) + laneD64 P (clsLane c) : ℕ) : ℝ) ≤
        ((ctrOf c ki * 2 ^ 32 + clsBand c * 2 ^ 20 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hhi_b
    rw [Nat.cast_add, Nat.cast_add, hct, hbscR] at h; exact h
  constructor
  · have : (ctrVal c ki : ℝ) - (clsBand c : ℝ) ≤ (laneLo64 P (clsLane c) : ℝ) / (2 ^ 20 : ℝ) := by
      rw [le_div_iff₀ h20]; linarith only [hloR]
    exact this.trans hH.1
  · have : (((laneLo64 P (clsLane c) + laneD64 P (clsLane c) : ℕ) : ℝ) / (2 ^ 20 : ℝ)) ≤
        (ctrVal c ki : ℝ) + (clsBand c : ℝ) := by
      rw [div_le_iff₀ h20]; push_cast; linarith only [hhiR]
    exact hH.2.trans this

/-! ### O(1) fastLog2, fastLogWith3 -/

def fastLog2 (p : ℕ) : ℕ :=
  let (e, x) := if Nat.ble 0x100000000 p then (32, Nat.shiftRight p 32) else (0, p)
  let (e, x) := if Nat.ble 0x10000 x then (Nat.add e 16, Nat.shiftRight x 16) else (e, x)
  let (e, x) := if Nat.ble 0x100 x then (Nat.add e 8, Nat.shiftRight x 8) else (e, x)
  let (e, x) := if Nat.ble 16 x then (Nat.add e 4, Nat.shiftRight x 4) else (e, x)
  let (e, x) := if Nat.ble 4 x then (Nat.add e 2, Nat.shiftRight x 2) else (e, x)
  if Nat.ble 2 x then Nat.add e 1 else e

theorem log2_shiftRight_add {x k : ℕ} (h : 2 ^ k ≤ x) : k + (x >>> k).log2 = x.log2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have hpos : 0 < x / 2 ^ k := Nat.div_pos h (by positivity)
  have h1 : 2 ^ (k + Nat.log 2 (x / 2 ^ k)) ≤ x := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hpos.ne')).trans (Nat.mul_div_le x (2 ^ k))
  have h2 : x < 2 ^ (k + Nat.log 2 (x / 2 ^ k) + 1) := by
    rw [Nat.add_assoc, pow_add]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x / 2 ^ k)
    have hd := Nat.div_add_mod x (2 ^ k)
    have hm := Nat.mod_lt x (by positivity : 0 < 2 ^ k)
    have hmul : 2 ^ k * (x / 2 ^ k + 1) ≤ 2 ^ k * 2 ^ (Nat.log 2 (x / 2 ^ k) + 1) :=
      Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  exact (Nat.log_eq_iff (by omega)).mpr ⟨h1, h2⟩ |>.symm

theorem fastLog2_step {k m e x : ℕ} (h2k : 2 ^ k = m) (hx : x < 2 ^ (2 * k)) :
    let p := if Nat.ble m x then (Nat.add e k, Nat.shiftRight x k) else (e, x)
    p.1 + p.2.log2 = e + x.log2 ∧ p.2 < 2 ^ k := by
  dsimp only
  by_cases h : m ≤ x
  · have hb : Nat.ble m x = true := Nat.ble_eq.mpr h
    rw [hb]; simp only [ite_true]
    have h2 : 2 ^ k ≤ x := h2k ▸ h
    refine ⟨?_, ?_⟩
    · change e + k + (x >>> k).log2 = e + x.log2
      rw [Nat.add_assoc, log2_shiftRight_add h2]
    · change x >>> k < 2 ^ k
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_add, show k + k = 2 * k by ring]; exact hx)
  · have hb : Nat.ble m x = false := by
      cases h' : Nat.ble m x with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h') h
    rw [hb]; simp only [Bool.false_eq_true, ite_false]
    exact ⟨trivial, h2k ▸ (by omega)⟩

theorem fastLog2_eq {p : ℕ} (hp : p < 2 ^ 64) : fastLog2 p = p.log2 := by
  unfold fastLog2
  have s32 := fastLog2_step (k := 32) (m := 0x100000000) (e := 0) (by norm_num) hp
  set p1 := if Nat.ble 0x100000000 p then (Nat.add 0 32, Nat.shiftRight p 32) else (0, p)
  have s16 := fastLog2_step (k := 16) (m := 0x10000) (e := p1.1) (by norm_num) s32.2
  set p2 := if Nat.ble 0x10000 p1.2 then (Nat.add p1.1 16, Nat.shiftRight p1.2 16) else (p1.1, p1.2)
  have s8 := fastLog2_step (k := 8) (m := 0x100) (e := p2.1) (by norm_num) s16.2
  set p3 := if Nat.ble 0x100 p2.2 then (Nat.add p2.1 8, Nat.shiftRight p2.2 8) else (p2.1, p2.2)
  have s4 := fastLog2_step (k := 4) (m := 16) (e := p3.1) (by norm_num) s8.2
  set p4 := if Nat.ble 16 p3.2 then (Nat.add p3.1 4, Nat.shiftRight p3.2 4) else (p3.1, p3.2)
  have s2 := fastLog2_step (k := 2) (m := 4) (e := p4.1) (by norm_num) s4.2
  set p5 := if Nat.ble 4 p4.2 then (Nat.add p4.1 2, Nat.shiftRight p4.2 2) else (p4.1, p4.2)
  have hfin : (if Nat.ble 2 p5.2 then Nat.add p5.1 1 else p5.1) = p5.1 + p5.2.log2 := by
    have hlt4 : p5.2 < 4 := s2.2
    have h0 : Nat.log2 0 = 0 := by decide
    have h1 : Nat.log2 1 = 0 := by decide
    have h2 : Nat.log2 2 = 1 := by decide
    have h3 : Nat.log2 3 = 1 := by decide
    have hcases : p5.2 = 0 ∨ p5.2 = 1 ∨ p5.2 = 2 ∨ p5.2 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [h, h0]; simp
    · rw [h, h1]; simp
    · rw [h, h2]; rfl
    · rw [h, h3]; rfl
  dsimp only
  rw [hfin, s2.1, s4.1, s8.1, s16.1, s32.1, Nat.zero_add]

def fastLogWith3 (mTab p : ℕ) : ℕ × ℕ :=
  let e := fastLog2 p
  let u := Nat.shiftLeft 1 e
  let pm := Nat.mul p 8192
  let k := Nat.shiftRight pm e
  let r := Nat.land pm (Nat.sub u 1)
  let z := Nat.div (Nat.shiftLeft r 48) (Nat.mul u k)
  let m := Nat.add (Nat.add (Nat.mul e 195103586505159) (mantissaFastWith mTab k)) z
  (Nat.sub m logFudge, Nat.add (Nat.add m (Nat.mul 17 e)) 18)

theorem fastLogWith3_eq {p : ℕ} (hp : p < 2 ^ 64) :
    fastLogWith3 mantissaPacked p = fastLog p := by
  rw [← fastLogWith_eq]; unfold fastLogWith3 fastLogWith; simp only [fastLog2_eq hp]

def tabLo3 (mTab S : ℕ) : ℕ :=
  Nat.shiftRight (fastLogWith3 mTab (Nat.add (Nat.mul 3 S) 1)).1 28

def tabHi3 (mTab S : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (fastLogWith3 mTab (Nat.mul 3 S)).2 28) 1

theorem tabLo3_eq {S : ℕ} (hS : 3 * S + 1 < 2 ^ 64) : tabLo3 mantissaPacked S = tabLo S := by
  unfold tabLo3 tabLo; rw [show Nat.add (Nat.mul 3 S) 1 = 3 * S + 1 from rfl, fastLogWith3_eq hS]; rfl

theorem tabHi3_eq {S : ℕ} (hS : 3 * S < 2 ^ 64) : tabHi3 mantissaPacked S = tabHi S := by
  unfold tabHi3 tabHi; rw [show Nat.mul 3 S = 3 * S from rfl, fastLogWith3_eq hS]; rfl

theorem tabHi_le_pow25 {S : ℕ} (hS0 : 0 < S) (hS : S ≤ nBlk * blockLen) :
    tabHi S ≤ 2 ^ 25 := by
  have hp0 : 0 < 3 * S := by omega
  have hS' : S ≤ 31792 * 1048576 := hS
  have hp37 : 3 * S < 2 ^ 37 := by
    have : 3 * (31792 * 1048576) < 2 ^ 37 := by norm_num
    omega
  have he : Nat.log 2 (3 * S) < 37 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hp0.ne').mpr hp37
  have hsound := scaledLogSound hp0
  have hfeq : fastLog (3 * S) = scaledLog (3 * S) := fastLog_eq tableOK (3 * S)
  have hdiff : (scaledLog (3 * S)).2 ≤ (scaledLog (3 * S)).1 + logFudge + 17 * Nat.log 2 (3 * S) + 18 := by
    unfold scaledLog; dsimp only; omega
  have hlog2 : Real.log (2 : ℝ) < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hlogp : Real.log ((3 * S : ℕ) : ℝ) < 26 := by
    have h1 : Real.log ((3 * S : ℕ) : ℝ) < Real.log ((2 ^ 37 : ℕ) : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hp37)
    have h2 : Real.log ((2 ^ 37 : ℕ) : ℝ) = 37 * Real.log (2 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; ring
    linarith
  have hsc1 : ((scaledLog (3 * S)).1 : ℝ) < (logScale : ℝ) * 26 := by
    have hls : (0 : ℝ) < logScale := by norm_num [logScale]
    have := hsound.1; nlinarith
  have hsc1_nat : (scaledLog (3 * S)).1 < 26 * logScale := by
    have : ((scaledLog (3 * S)).1 : ℝ) < ((26 * logScale : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsc2 : (fastLog (3 * S)).2 < 27 * 2 ^ 48 := by
    rw [hfeq]
    have h1 : logScale = 2 ^ 48 := rfl
    have h2 : logFudge + 17 * 37 + 18 < 2 ^ 48 := by norm_num [logFudge]
    omega
  unfold tabHi; rw [Nat.shiftRight_eq_div_pow]
  have hdiv : (fastLog (3 * S)).2 / 2 ^ 28 < 27 * 2 ^ 20 := by
    apply Nat.div_lt_of_lt_mul
    calc (fastLog (3 * S)).2 < 27 * 2 ^ 48 := hsc2
      _ = 2 ^ 28 * (27 * 2 ^ 20) := by norm_num
  have : 27 * 2 ^ 20 < 2 ^ 25 := by norm_num
  omega


/-! ### 6-Group 2M-Only Pure-CPS RoughCtx & Block Loops -/

structure RoughCtx where
  ps      : List (ℕ × ℕ)
  mTab    : ℕ
  maskAll : ℕ
  m4      : ℕ
  m16     : ℕ
  m30     : ℕ
  m32_128 : ℕ
  m64_128 : ℕ
  m32_256 : ℕ
  m64_256 : ℕ
  sp16_128 : List (ℕ × ℕ × ℕ)
  sp16_256 : List (ℕ × ℕ × ℕ)
  sp32_128 : List (ℕ × ℕ × ℕ)
  sp32_256 : List (ℕ × ℕ × ℕ)
  splA : ℕ
  splB : ℕ
  splC : ℕ
  splD : ℕ
  splE : ℕ
  splF : ℕ
  bndA : ℕ
  bndB : ℕ
  bndC : ℕ
  bndD : ℕ
  bndE : ℕ
  bndF : ℕ
  g32A : ℕ
  g32B : ℕ
  g32C : ℕ
  g32D : ℕ
  g32E : ℕ
  g32F : ℕ
  g63A : ℕ
  g63B : ℕ
  g63C : ℕ
  g63D : ℕ
  g63E : ℕ
  g63F : ℕ
  msk32A : ℕ
  msk32B : ℕ
  msk32C : ℕ
  msk32D : ℕ
  msk32E : ℕ
  msk32F : ℕ
  gA : GrpCtx
  gB : GrpCtx
  gC : GrpCtx
  gD : GrpCtx
  gE : GrpCtx
  gF : GrpCtx
  rotA : ℕ × ℕ × ℕ
  rotB : ℕ × ℕ × ℕ
  rotC : ℕ × ℕ × ℕ
  rotD : ℕ × ℕ × ℕ
  rotE : ℕ × ℕ × ℕ
  rotF : ℕ × ℕ × ℕ

noncomputable def mkRoughCtx {α : Type} (k : RoughCtx → α) : α :=
  forcePatList (precomputeGroups blockLen grp562) fun ps =>
  forceNat mantissaPacked fun mTab =>
  forceNat (allBits blockLen) fun maskAll =>
  forceNat (repK 18 1 4) fun m4 =>
  forceNat (repK 14 15 16) fun m16 =>
  forceNat (repK 8 (allBits 30) 128) fun m30 =>
  forceNat (repK 7 0xffffffff 128) fun m32_128 =>
  forceNat (repK 7 0xffffffffffffffff 128) fun m64_128 =>
  forceNat (repK 8 0xffffffff 128) fun m32_256 =>
  forceNat (repK 8 0xffffffffffffffff 128) fun m64_256 =>
  forceSpreadList (mkSpreadList 16 128 7 7) fun sp16_128 =>
  forceSpreadList (mkSpreadList 16 128 8 8) fun sp16_256 =>
  forceSpreadList (mkSpreadList 32 128 7 7) fun sp32_128 =>
  forceSpreadList (mkSpreadList 32 128 8 8) fun sp32_256 =>
  forceNat splGrpA fun splA =>
  forceNat splGrpB fun splB =>
  forceNat splGrpC fun splC =>
  forceNat splGrpD fun splD =>
  forceNat splGrpE fun splE =>
  forceNat splGrpF fun splF =>
  forceNat bandScA fun bndA =>
  forceNat bandScB fun bndB =>
  forceNat bandScC fun bndC =>
  forceNat bandScD fun bndD =>
  forceNat bandScE fun bndE =>
  forceNat bandScF fun bndF =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 112))) fun g32A =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 128))) fun g32B =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 144))) fun g32C =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 162))) fun g32D =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 186))) fun g32E =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 204))) fun g32F =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 112))) fun g63A =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 128))) fun g63B =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 144))) fun g63C =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 162))) fun g63D =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 186))) fun g63E =>
  forceNat (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 204))) fun g63F =>
  forceNat (allBits (32 * 112)) fun msk32A =>
  forceNat (allBits (32 * 128)) fun msk32B =>
  forceNat (allBits (32 * 144)) fun msk32C =>
  forceNat (allBits (32 * 162)) fun msk32D =>
  forceNat (allBits (32 * 186)) fun msk32E =>
  forceNat (allBits (32 * 204)) fun msk32F =>
  mkGrpCtx 100064 [53, 59] fun gA =>
  mkGrpCtx 130784 [61, 67] fun gB =>
  mkGrpCtx 82928 [71, 73] fun gC =>
  mkGrpCtx 104912 [79, 83] fun gD =>
  mkGrpCtx 138128 [89, 97] fun gE =>
  mkGrpCtx 166448 [101, 103] fun gF =>
  forceShift (mkRot2M 100064) fun rotA =>
  forceShift (mkRot2M 130784) fun rotB =>
  forceShift (mkRot2M 82928)  fun rotC =>
  forceShift (mkRot2M 104912) fun rotD =>
  forceShift (mkRot2M 138128) fun rotE =>
  forceShift (mkRot2M 166448) fun rotF =>
    k ⟨ps, mTab, maskAll, m4, m16, m30,
       m32_128, m64_128, m32_256, m64_256,
       sp16_128, sp16_256, sp32_128, sp32_256,
       splA, splB, splC, splD, splE, splF,
       bndA, bndB, bndC, bndD, bndE, bndF,
       g32A, g32B, g32C, g32D, g32E, g32F,
       g63A, g63B, g63C, g63D, g63E, g63F,
       msk32A, msk32B, msk32C, msk32D, msk32E, msk32F,
       gA, gB, gC, gD, gE, gF,
       rotA, rotB, rotC, rotD, rotE, rotF⟩

noncomputable def mulWeight (cnt tL tD : ℕ) : ℕ :=
  forceNat (Nat.add tL (Nat.shiftLeft tD 64)) fun w => Nat.mul cnt w

def widthPre (t : ℕ) : ℕ :=
  if Nat.beq t 0 then 8192 else 65536

noncomputable def countSubPre (ctx : RoughCtx) (F S W maskW : ℕ) : ℕ → State6 → State6
  | 0, st => st
  | k + 1, st =>
    forceNat (Nat.land F maskW) fun subF =>
    forceNat (Nat.land subF ctx.m4) fun f0 =>
    forceNat (Nat.land (Nat.shiftRight subF 1) ctx.m4) fun f1 =>
    forceNat (Nat.land (Nat.shiftRight subF 2) ctx.m4) fun f2 =>
    forceNat (Nat.land (Nat.shiftRight subF 3) ctx.m4) fun f3 =>
    forceNat (spreadList ctx.sp16_256 (packGrp16Fold1 ctx.m16 S ctx.gA f0 f1 f2 f3)) fun cA =>
    forceNat (spreadList ctx.sp16_256 (packGrp16Fold1 ctx.m16 S ctx.gB f0 f1 f2 f3)) fun cB =>
    forceNat (spreadList ctx.sp16_256 (packGrp16Fold1 ctx.m16 S ctx.gC f0 f1 f2 f3)) fun cC =>
    forceNat (spreadList ctx.sp16_256 (packGrp16Fold1 ctx.m16 S ctx.gD f0 f1 f2 f3)) fun cD =>
    forceNat (spreadList ctx.sp16_256 (packGrp16Fold1 ctx.m16 S ctx.gE f0 f1 f2 f3)) fun cE =>
    forceNat (spreadList ctx.sp16_256 (packGrp16Fold1 ctx.m16 S ctx.gF f0 f1 f2 f3)) fun cF =>
    forceNat (tabLo3 ctx.mTab S) fun tL =>
    forceNat (Nat.sub (tabHi3 ctx.mTab (Nat.add S W)) tL) fun tD =>
    forceNat (Nat.add st.pA (mulWeight cA tL tD)) fun pA' =>
    forceNat (Nat.add st.pB (mulWeight cB tL tD)) fun pB' =>
    forceNat (Nat.add st.pC (mulWeight cC tL tD)) fun pC' =>
    forceNat (Nat.add st.pD (mulWeight cD tL tD)) fun pD' =>
    forceNat (Nat.add st.pE (mulWeight cE tL tD)) fun pE' =>
    forceNat (Nat.add st.pF (mulWeight cF tL tD)) fun pF' =>
    forceNat (Nat.shiftRight F W) fun F' =>
    forceNat (Nat.add S W) fun S' =>
      countSubPre ctx F' S' W maskW k ⟨pA', pB', pC', pD', pE', pF'⟩

noncomputable def stepBlockPre (ctx : RoughCtx) (t : ℕ) (st : State6) : State6 :=
  forceNat (Nat.mul blockLen t) fun S0 =>
  let W := widthPre t
  let N := Nat.div blockLen W
  forceNat (allBits W) fun maskW =>
  forceNat (blockSurv (Nat.mul 524288 t) ctx.ps ctx.maskAll) fun F =>
    countSubPre ctx F S0 W maskW N st

noncomputable def checkGrpK (sp32 : List (ℕ × ℕ × ℕ)) (m30 m32 m64 L sh maskR spl msk32 g32 g63 bnd first last P idx : ℕ)
    (sc : SplCache) (k : SplCache → Bool) : Bool :=
  if Nat.ble first idx && Nat.ble idx last then
    let ki := Nat.sub idx first
    match refreshSpl sp32 m30 L spl msk32 g32 (Nat.shiftRight ki sh) sc with
    | none => false
    | some sc' =>
      if bandCheckCached m32 m64 sh g63 bnd P sc'.y0 sc'.dy (Nat.land ki maskR) then k sc'
      else false
  else k sc

noncomputable def stepBlock1MK (ctx : RoughCtx) (t : ℕ)
    (k : U16 → U16 → U16 → U16 → U16 → U16 → Bool) : Bool :=
  forceNat (blockSurv (Nat.mul 524288 t) ctx.ps ctx.maskAll) fun F =>
  forceNat (Nat.land F ctx.m4) fun f0 =>
  forceNat (Nat.land (Nat.shiftRight F 1) ctx.m4) fun f1 =>
  forceNat (Nat.land (Nat.shiftRight F 2) ctx.m4) fun f2 =>
  forceNat (Nat.land (Nat.shiftRight F 3) ctx.m4) fun f3 =>
  mkU16Tree4 ctx.m16 ctx.gA.P ctx.gA.m1 ctx.gA.m2 ctx.gA.m4 ctx.gA.m8 f0 f1 f2 f3 fun uA =>
  mkU16Tree4 ctx.m16 ctx.gB.P ctx.gB.m1 ctx.gB.m2 ctx.gB.m4 ctx.gB.m8 f0 f1 f2 f3 fun uB =>
  mkU16Tree4 ctx.m16 ctx.gC.P ctx.gC.m1 ctx.gC.m2 ctx.gC.m4 ctx.gC.m8 f0 f1 f2 f3 fun uC =>
  mkU16Tree4 ctx.m16 ctx.gD.P ctx.gD.m1 ctx.gD.m2 ctx.gD.m4 ctx.gD.m8 f0 f1 f2 f3 fun uD =>
  mkU16Tree4 ctx.m16 ctx.gE.P ctx.gE.m1 ctx.gE.m2 ctx.gE.m4 ctx.gE.m8 f0 f1 f2 f3 fun uE =>
  mkU16Tree4 ctx.m16 ctx.gF.P ctx.gF.m1 ctx.gF.m2 ctx.gF.m4 ctx.gF.m8 f0 f1 f2 f3 fun uF =>
    k uA uB uC uD uE uF

def state6Eq (a b : State6) : Bool :=
  Nat.beq a.pA b.pA && Nat.beq a.pB b.pB && Nat.beq a.pC b.pC &&
  Nat.beq a.pD b.pD && Nat.beq a.pE b.pE && Nat.beq a.pF b.pF

theorem state6Eq_eq {a b : State6} (h : state6Eq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  unfold state6Eq at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

noncomputable def blockLoopPreGo (ctx : RoughCtx) :
    ℕ → ℕ → State6 → (State6 → Bool) → Bool
  | 0, _, st, check => check st
  | n + 1, t, st, check =>
    forceNat (Nat.add t 1) fun tNext =>
      blockLoopPreGo ctx n tNext (stepBlockPre ctx t st) check

noncomputable def blockLoopPre (n t : ℕ) (st : State6) (check : State6 → Bool) : Bool :=
  mkRoughCtx fun ctx => blockLoopPreGo ctx n t st check

noncomputable def loop2K (ctx : RoughCtx) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    SplCache → SplCache → SplCache → SplCache → SplCache → SplCache → (State6 → Bool) → Bool
  | 0, _, pA, pB, pC, pD, pE, pF, _, _, _, _, _, _, check =>
    check ⟨pA, pB, pC, pD, pE, pF⟩
  | n2 + 1, k, pA, pB, pC, pD, pE, pF, scA, scB, scC, scD, scE, scF, check =>
    forceNat (Nat.mul 2 k) fun t0 =>
    stepBlock1MK ctx t0 fun uA0 uB0 uC0 uD0 uE0 uF0 =>
    stepBlock1MK ctx (Nat.add t0 1) fun uA1 uB1 uC1 uD1 uE1 uF1 =>
    forceNat (Nat.mul 2097152 k) fun S0 =>
    forceNat (tabLo3 ctx.mTab S0) fun tL0 =>
    forceNat (tabHi3 ctx.mTab (Nat.add S0 2097152)) fun tH1 =>
    addRotU16 ctx.rotA uA0 uA1 fun uA2 =>
    addRotU16 ctx.rotB uB0 uB1 fun uB2 =>
    addRotU16 ctx.rotC uC0 uC1 fun uC2 =>
    addRotU16 ctx.rotD uD0 uD1 fun uD2 =>
    addRotU16 ctx.rotE uE0 uE1 fun uE2 =>
    addRotU16 ctx.rotF uF0 uF1 fun uF2 =>
    forceNat (spreadList ctx.sp16_128 (packPair_2M 848  S0 ctx.gA uA2)) fun cA =>
    forceNat (spreadList ctx.sp16_128 (packPair_2M 976  S0 ctx.gB uB2)) fun cB =>
    forceNat (spreadList ctx.sp16_256 (packPair_2M 1136 S0 ctx.gC uC2)) fun cC =>
    forceNat (spreadList ctx.sp16_256 (packPair_2M 1264 S0 ctx.gD uD2)) fun cD =>
    forceNat (spreadList ctx.sp16_256 (packPair_2M 1424 S0 ctx.gE uE2)) fun cE =>
    forceNat (spreadList ctx.sp16_256 (packPair_2M 1616 S0 ctx.gF uF2)) fun cF =>
    forceNat (Nat.sub tH1 tL0) fun tD2 =>
    forceNat (Nat.add pA (mulWeight cA tL0 tD2)) fun pA' =>
    forceNat (Nat.add pB (mulWeight cB tL0 tD2)) fun pB' =>
    forceNat (Nat.add pC (mulWeight cC tL0 tD2)) fun pC' =>
    forceNat (Nat.add pD (mulWeight cD tL0 tD2)) fun pD' =>
    forceNat (Nat.add pE (mulWeight cE tL0 tD2)) fun pE' =>
    forceNat (Nat.add pF (mulWeight cF tL0 tD2)) fun pF' =>
    forceNat (Nat.add k 1) fun kNext =>
    checkGrpK ctx.sp32_128 ctx.m30 ctx.m32_128 ctx.m64_128 112 7 127 ctx.splA ctx.msk32A ctx.g32A ctx.g63A ctx.bndA 1589 15895 pA' kNext scA fun scA1 =>
    checkGrpK ctx.sp32_128 ctx.m30 ctx.m32_128 ctx.m64_128 128 7 127 ctx.splB ctx.msk32B ctx.g32B ctx.g63B ctx.bndB 1589 15895 pB' kNext scB fun scB1 =>
    checkGrpK ctx.sp32_256 ctx.m30 ctx.m32_256 ctx.m64_256 144 7 127 ctx.splC ctx.msk32C ctx.g32C ctx.g63C ctx.bndC 1589 15895 pC' kNext scC fun scC1 =>
    checkGrpK ctx.sp32_256 ctx.m30 ctx.m32_256 ctx.m64_256 162 7 127 ctx.splD ctx.msk32D ctx.g32D ctx.g63D ctx.bndD 1589 15895 pD' kNext scD fun scD1 =>
    checkGrpK ctx.sp32_256 ctx.m30 ctx.m32_256 ctx.m64_256 186 7 127 ctx.splE ctx.msk32E ctx.g32E ctx.g63E ctx.bndE 1589 15895 pE' kNext scE fun scE1 =>
    checkGrpK ctx.sp32_256 ctx.m30 ctx.m32_256 ctx.m64_256 204 7 127 ctx.splF ctx.msk32F ctx.g32F ctx.g63F ctx.bndF 1589 15895 pF' kNext scF fun scF1 =>
      loop2K ctx n2 kNext pA' pB' pC' pD' pE' pF' scA1 scB1 scC1 scD1 scE1 scF1 check

noncomputable def blockLoop2 (n2 k : ℕ) (st : State6) (check : State6 → Bool) : Bool :=
  mkRoughCtx fun ctx =>
    let z : SplCache := ⟨999999, 0, 0⟩
    loop2K ctx n2 k st.pA st.pB st.pC st.pD st.pE st.pF z z z z z z check

/-! ### Soundness Helpers: `allBits_eq`, `mulWeight_packW`, `rough_prefix_add`, `grpState_add`, `stdRoughCtx` -/

theorem allBits_eq (n : ℕ) : allBits n = 2 ^ n - 1 := by
  unfold allBits
  rw [show Nat.shiftLeft 1 n = 1 <<< n from rfl, Nat.shiftLeft_eq, Nat.one_mul]; rfl

theorem mulWeight_packW {L tL tD : ℕ} {f : ℕ → ℕ} :
    mulWeight (packW 128 L f) tL tD = packW 128 L (fun j => f j * tL + (f j * tD) * 2 ^ 64) := by
  unfold mulWeight; rw [forceNat_eq]
  change packW 128 L f * (tL + (tD <<< 64)) = _
  rw [Nat.shiftLeft_eq, packW_mul_scalar]
  unfold packW; refine Finset.sum_congr rfl fun j _ => by ring

theorem rough_prefix_add {F S W q a : ℕ} (hSe : S % 2 = 0) (hWe : W % 2 = 0) (hW0 : 0 < W)
    (hF : ∀ j < W, F.testBit j = true ↔ cutoff < (val6 0 (S + j)).minFac) :
    let s0 := ∑ k ∈ residuePrefix q (3 * S) a, roughWeight k
    let s1 := ∑ k ∈ residuePrefix q (3 * (S + W)) a, roughWeight k
    let cnt := survCount F W S q a
    s0 + (cnt : ℝ) * ((tabLo S : ℝ) / (2 ^ 20 : ℝ)) ≤ s1 ∧
    s1 ≤ s0 + (cnt : ℝ) * ((tabHi (S + W) : ℝ) / (2 ^ 20 : ℝ)) := by
  dsimp only
  have hsplit : residuePrefix q (3 * (S + W)) a =
      residuePrefix q (3 * S) a ∪ (Finset.Ioc (3 * S) (3 * (S + W))).filter (fun k => k % q = a) := by
    ext k; simp only [residuePrefix, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (residuePrefix q (3 * S) a)
      ((Finset.Ioc (3 * S) (3 * (S + W))).filter (fun k => k % q = a)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  let A := (Finset.Ioc (3 * S) (3 * (S + W))).filter (fun k => k % q = a)
  let A' := A.filter (fun k => cutoff < k.minFac)
  have hA_eq : (∑ k ∈ A, roughWeight k) = ∑ k ∈ A', Real.log (k : ℝ) := by
    dsimp only [A']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by unfold roughWeight; rfl
  rw [hA_eq]
  let B := (Finset.range W).filter (fun j => F.testBit j = true ∧ val6 0 (S + j) % q = a)
  have hsum_bij : (∑ k ∈ A', Real.log (k : ℝ)) = ∑ j ∈ B, Real.log ((val6 0 (S + j) : ℕ) : ℝ) := by
    symm
    refine Finset.sum_bij (fun j _ => val6 0 (S + j)) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjr, htb, hmod⟩ := Finset.mem_filter.mp hj
      have hjW := Finset.mem_range.mp hjr
      have hrough := (hF j hjW).mp htb
      have hbounds : 3 * S < val6 0 (S + j) ∧ val6 0 (S + j) ≤ 3 * (S + W) := by unfold val6; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hbounds, hmod⟩, hrough⟩
    · intro j1 _ j2 _ he
      have h1 : val6 0 (S + j1) = val6 0 (S + j2) := he
      unfold val6 at h1; omega
    · intro k hk
      obtain ⟨hkA, hrough⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkIoc, hmod⟩ := Finset.mem_filter.mp hkA
      obtain ⟨hkLo, hkHi⟩ := Finset.mem_Ioc.mp hkIoc
      have hk563 := rough_ge_563 hrough
      have h2 : ¬ 2 ∣ k := fun hd => by
        have := Nat.minFac_le_of_dvd (by decide) hd; change 562 < k.minFac at hrough; omega
      have h3 : ¬ 3 ∣ k := fun hd => by
        have := Nat.minFac_le_of_dvd (by decide) hd; change 562 < k.minFac at hrough; omega
      have hmod6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
      let j := 2 * ((k - 3 * S) / 6) + (if k % 6 = 1 then 0 else 1)
      have hj_val : val6 0 (S + j) = k := by
        dsimp [j]; unfold val6; rcases hmod6 with h | h <;> simp [h] <;> omega
      have hjW : j < W := by dsimp [j]; rcases hmod6 with h | h <;> simp [h] <;> omega
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjW, (hF j hjW).mpr (hj_val.symm ▸ hrough),
        hj_val.symm ▸ hmod⟩, hj_val⟩
    · intro j _; rfl
  rw [hsum_bij]
  have hlo_sum : (B.card : ℝ) * ((tabLo S : ℝ) / (2 ^ 20 : ℝ)) ≤ ∑ j ∈ B, Real.log ((val6 0 (S + j) : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => tabLo_le_log (by unfold val6; omega)
  have hhi_sum : (∑ j ∈ B, Real.log ((val6 0 (S + j) : ℕ) : ℝ)) ≤ (B.card : ℝ) * ((tabHi (S + W) : ℝ) / (2 ^ 20 : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => by
      have hjW := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact log_le_tabHi (by unfold val6; omega) (by unfold val6; omega)
  have hBc : B.card = survCount F W S q a := rfl
  rw [hBc] at hlo_sum hhi_sum
  constructor <;> linarith

theorem grpState_add {g S W P F : ℕ} {f : ℕ → ℕ}
    (hG : GrpState g S P) (hW0 : 0 < W) (hSe : S % 2 = 0) (hWe : W % 2 = 0)
    (hSW : S + W ≤ nBlk * blockLen)
    (hF : ∀ j < W, F.testBit j = true ↔ cutoff < (val6 0 (S + j)).minFac)
    (hf_le : ∀ j < grpLen g, f j ≤ W)
    (hf_eq : ∀ c < 924, clsGrp c = g → f (clsLane c) = survCount F W S (clsQ c) (clsA c)) :
    GrpState g (S + W) (P + mulWeight (packW 128 (grpLen g) f) (tabLo S) (tabHi (S + W) - tabLo S)) := by
  set L := grpLen g
  set tL := tabLo S
  set tH := tabHi (S + W)
  set tD := tH - tL
  have htH_le : tH ≤ 2 ^ 25 := tabHi_le_pow25 (by omega) hSW
  have htL_le : tL ≤ tH := tabLo_le_tabHi (by omega)
  have htD_le : tD ≤ 2 ^ 25 := by omega
  have hP_pack : P = packW 128 L (fun j => laneLo64 P j + laneD64 P j * 2 ^ 64) := by
    conv_lhs => rw [packW_of_lt (w := 128) (L := L) (by decide) hG.1]
    unfold packW; refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (· * _) ?_
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only; unfold laneLo64 laneD64
    rw [Nat.add_comm, Nat.mul_comm _ (2 ^ 64),
      Nat.testBit_two_pow_mul_add _ (by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num))]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases h64 : i < 64
    · have h128 : i < 128 := by omega
      simp [h64, h128]
    · have hiff : decide (i - 64 < 64) = decide (i < 128) := by
        by_cases h128 : i < 128
        · have hlt : i - 64 < 64 := by omega
          simp [h128, hlt]
        · have hge : ¬ (i - 64 < 64) := by omega
          simp [h128, hge]
      rw [hiff, show 128 * j + 64 + (i - 64) = 128 * j + i by omega]; simp [h64]
  let newLo : ℕ → ℕ := fun j => laneLo64 P j + f j * tL
  let newD : ℕ → ℕ := fun j => laneD64 P j + f j * tD
  have hSW_b : 2 ^ 25 * (S + W) < 2 ^ 61 :=
    calc 2 ^ 25 * (S + W) ≤ 2 ^ 25 * (31792 * 1048576) := Nat.mul_le_mul_left _ hSW
      _ < 2 ^ 61 := by norm_num
  have hnewLo_le : ∀ j < L, newLo j ≤ 2 ^ 25 * (S + W) := fun j hj => by
    have h1 := (hG.2.1 j hj).1
    have h2 : f j * tL ≤ W * 2 ^ 25 := Nat.mul_le_mul (hf_le j hj) (le_trans htL_le htH_le)
    dsimp only [newLo]; rw [Nat.mul_add]; omega
  have hnewD_le : ∀ j < L, newD j ≤ 2 ^ 25 * (S + W) := fun j hj => by
    have h1 := (hG.2.1 j hj).2
    have h2 : f j * tD ≤ W * 2 ^ 25 := Nat.mul_le_mul (hf_le j hj) htD_le
    dsimp only [newD]; rw [Nat.mul_add]; omega
  have hnewLo_lt64 : ∀ j < L, newLo j < 2 ^ 64 := fun j hj =>
    lt_of_le_of_lt (hnewLo_le j hj) (lt_trans hSW_b (by norm_num))
  have hnewD_lt64 : ∀ j < L, newD j < 2 ^ 64 := fun j hj =>
    lt_of_le_of_lt (hnewD_le j hj) (lt_trans hSW_b (by norm_num))
  have hnew_lt128 : ∀ j < L, newLo j + newD j * 2 ^ 64 < 2 ^ 128 := fun j hj => by
    have h1 := hnewLo_lt64 j hj; have h2 := hnewD_lt64 j hj
    have hmul : newD j * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    have htot : 2 ^ 64 + (2 ^ 64 - 1) * 2 ^ 64 = 2 ^ 128 := by norm_num
    omega
  have hP'_eq : P + mulWeight (packW 128 L f) tL tD = packW 128 L (fun j => newLo j + newD j * 2 ^ 64) := by
    rw [mulWeight_packW]; conv_lhs => rw [hP_pack]
    rw [packW_add]; unfold packW; refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (· * _) ?_; dsimp only [newLo, newD]; ring
  have hlo_get : ∀ j < L, laneLo64 (P + mulWeight (packW 128 L f) tL tD) j = newLo j := by
    intro j hj; rw [hP'_eq]; unfold laneLo64
    have hget := packW_get (w := 128) (L := L) hj hnew_lt128
    have h1 : (packW 128 L (fun j => newLo j + newD j * 2 ^ 64) >>> (128 * j)) &&& (2 ^ 64 - 1) =
        (((packW 128 L (fun j => newLo j + newD j * 2 ^ 64) >>> (128 * j)) &&& (2 ^ 128 - 1))) &&& (2 ^ 64 - 1) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases h64 : i < 64
      · have h128 : i < 128 := by omega
        simp [h64, h128]
      · simp [h64]
    rw [h1, hget, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm _ (2 ^ 64),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hnewLo_lt64 j hj)]
  have hd_get : ∀ j < L, laneD64 (P + mulWeight (packW 128 L f) tL tD) j = newD j := by
    intro j hj; rw [hP'_eq]; unfold laneD64
    have hget := packW_get (w := 128) (L := L) hj hnew_lt128
    have h1 : (packW 128 L (fun j => newLo j + newD j * 2 ^ 64) >>> (128 * j + 64)) &&& (2 ^ 64 - 1) =
        ((((packW 128 L (fun j => newLo j + newD j * 2 ^ 64) >>> (128 * j)) &&& (2 ^ 128 - 1)) >>> 64)) &&& (2 ^ 64 - 1) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      by_cases h64 : i < 64
      · have h128 : 64 + i < 128 := by omega
        rw [show 128 * j + (64 + i) = 128 * j + 64 + i by omega]; simp [h64, h128]
      · simp [h64]
    rw [h1, hget, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 64),
      Nat.div_eq_of_lt (hnewLo_lt64 j hj), Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (hnewD_lt64 j hj)]
  refine ⟨by rw [hP'_eq]; exact packW_lt hnew_lt128, fun j hj => ⟨by rw [hlo_get j hj]; exact hnewLo_le j hj,
    by rw [hd_get j hj]; exact hnewD_le j hj⟩, ?_⟩
  intro c hc hcg
  have hmeta := natEvery_cover clsMetaCheck 924 0 clsMetaAll_ok c (Nat.zero_le _) (by omega)
  unfold clsMetaCheck at hmeta
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hmeta
  have hlaneL : clsLane c < L := by dsimp only [L]; rw [← hcg]; exact hmeta.1.1.1.1.1.1.1.2
  rw [hlo_get (clsLane c) hlaneL, hd_get (clsLane c) hlaneL]
  have hH0 := hG.2.2 c hc hcg
  have hadd := rough_prefix_add (F := F) (S := S) (W := W) (q := clsQ c) (a := clsA c) hSe hWe hW0 hF
  have hfc := hf_eq c hc hcg
  unfold Holds at hH0 ⊢; dsimp only at hH0 hadd ⊢
  have hsum_new : newLo (clsLane c) + newD (clsLane c) =
      (laneLo64 P (clsLane c) + laneD64 P (clsLane c)) + f (clsLane c) * tH := by
    dsimp only [newLo, newD, tD]
    have : f (clsLane c) * tL + f (clsLane c) * (tH - tL) = f (clsLane c) * tH := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' htL_le]
    omega
  rw [hsum_new]; dsimp only [newLo]; rw [hfc]
  have hloR : ((laneLo64 P (clsLane c) + survCount F W S (clsQ c) (clsA c) * tL : ℕ) : ℝ) / (2 ^ 20 : ℝ) =
      (laneLo64 P (clsLane c) : ℝ) / (2 ^ 20 : ℝ) +
      (survCount F W S (clsQ c) (clsA c) : ℝ) * ((tL : ℝ) / (2 ^ 20 : ℝ)) := by push_cast; ring
  have hhiR : (((laneLo64 P (clsLane c) + laneD64 P (clsLane c)) + survCount F W S (clsQ c) (clsA c) * tH : ℕ) : ℝ) / (2 ^ 20 : ℝ) =
      ((laneLo64 P (clsLane c) + laneD64 P (clsLane c) : ℕ) : ℝ) / (2 ^ 20 : ℝ) +
      (survCount F W S (clsQ c) (clsA c) : ℝ) * ((tH : ℝ) / (2 ^ 20 : ℝ)) := by push_cast; ring
  rw [hloR, hhiR]
  constructor <;> linarith


theorem state_zero : State6At 0 ⟨0, 0, 0, 0, 0, 0⟩ := by
  have hz : ∀ g, GrpState g 0 0 := fun g => by
    refine ⟨Nat.pow_pos (by decide : 0 < 2), fun j _ => ⟨by simp [laneLo64], by simp [laneD64]⟩, fun c _ _ => ?_⟩
    unfold Holds laneLo64 laneD64; dsimp only
    have hempty : ∑ k ∈ residuePrefix (clsQ c) 0 (clsA c), roughWeight k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hk0 : k = 0 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
      subst hk0; unfold roughWeight; simp [cutoff]
    rw [hempty]; simp
  exact ⟨hz 0, hz 1, hz 2, hz 3, hz 4, hz 5⟩

theorem survCount_le_W (F W S q a : ℕ) : survCount F W S q a ≤ W := by
  unfold survCount; exact (Finset.card_filter_le _ _).trans (by simp)

theorem mkQCtxF_eq {α : Sort u} (q : ℕ) (k : QCtxF → α) :
    mkQCtxF q k = k (mkQCtxF q id) := by
  unfold mkQCtxF
  repeat rw [forceNat_eq]
  rfl

theorem mkQCtxList_eq {α : Sort u} (qs : List ℕ) (k : List QCtxF → α) :
    mkQCtxList qs k = k (qs.map fun q => mkQCtxF q id) := by
  induction qs generalizing k with
  | nil => rfl
  | cons q rest ih => unfold mkQCtxList; rw [mkQCtxF_eq, ih]; rfl

theorem mkGrpCtx_eq {α : Sort u} (P : ℕ) (qs : List ℕ) (k : GrpCtx → α) :
    mkGrpCtx P qs k = k ⟨P, 2 ^ P - 1, 2 ^ (2 * P) - 1, 2 ^ (4 * P) - 1, 2 ^ (8 * P) - 1,
      qs.map fun q => mkQCtxF q id⟩ := by
  unfold mkGrpCtx
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, mkQCtxList_eq]
  have h1 : ∀ n, Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := fun n => by
    rw [show Nat.shiftLeft 1 n = 1 <<< n from rfl, Nat.shiftLeft_eq, Nat.one_mul]; rfl
  rw [h1, h1, h1, h1]; rfl

noncomputable def stdRoughCtx : RoughCtx := mkRoughCtx id

theorem stdRoughCtx_eq : stdRoughCtx =
    ⟨precomputeGroups blockLen grp562, mantissaPacked, allBits blockLen,
     repK 18 1 4, repK 14 15 16, repK 8 (allBits 30) 128,
     repK 7 0xffffffff 128, repK 7 0xffffffffffffffff 128,
     repK 8 0xffffffff 128, repK 8 0xffffffffffffffff 128,
     mkSpreadList 16 128 7 7, mkSpreadList 16 128 8 8,
     mkSpreadList 32 128 7 7, mkSpreadList 32 128 8 8,
     splGrpA, splGrpB, splGrpC, splGrpD, splGrpE, splGrpF,
     bandScA, bandScB, bandScC, bandScD, bandScE, bandScF,
     Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 112)),
     Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 128)),
     Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 144)),
     Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 162)),
     Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 186)),
     Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * 204)),
     Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 112)),
     Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 128)),
     Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 144)),
     Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 162)),
     Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 186)),
     Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * 204)),
     allBits (32 * 112), allBits (32 * 128), allBits (32 * 144), allBits (32 * 162), allBits (32 * 186), allBits (32 * 204),
     ⟨100064, 2 ^ 100064 - 1, 2 ^ (2 * 100064) - 1, 2 ^ (4 * 100064) - 1, 2 ^ (8 * 100064) - 1, [mkQCtxF 53 id, mkQCtxF 59 id]⟩,
     ⟨130784, 2 ^ 130784 - 1, 2 ^ (2 * 130784) - 1, 2 ^ (4 * 130784) - 1, 2 ^ (8 * 130784) - 1, [mkQCtxF 61 id, mkQCtxF 67 id]⟩,
     ⟨82928, 2 ^ 82928 - 1, 2 ^ (2 * 82928) - 1, 2 ^ (4 * 82928) - 1, 2 ^ (8 * 82928) - 1, [mkQCtxF 71 id, mkQCtxF 73 id]⟩,
     ⟨104912, 2 ^ 104912 - 1, 2 ^ (2 * 104912) - 1, 2 ^ (4 * 104912) - 1, 2 ^ (8 * 104912) - 1, [mkQCtxF 79 id, mkQCtxF 83 id]⟩,
     ⟨138128, 2 ^ 138128 - 1, 2 ^ (2 * 138128) - 1, 2 ^ (4 * 138128) - 1, 2 ^ (8 * 138128) - 1, [mkQCtxF 89 id, mkQCtxF 97 id]⟩,
     ⟨166448, 2 ^ 166448 - 1, 2 ^ (2 * 166448) - 1, 2 ^ (4 * 166448) - 1, 2 ^ (8 * 166448) - 1, [mkQCtxF 101 id, mkQCtxF 103 id]⟩,
     mkRot2M 100064, mkRot2M 130784, mkRot2M 82928,
     mkRot2M 104912, mkRot2M 138128, mkRot2M 166448⟩ := by
  unfold stdRoughCtx mkRoughCtx
  rw [forcePatList_eq]
  repeat rw [forceNat_eq]
  repeat rw [forceSpreadList_eq]
  repeat rw [forceNat_eq]
  repeat rw [mkGrpCtx_eq]
  repeat rw [forceShift_eq]
  rfl

theorem mkRoughCtx_eq {α : Type} (k : RoughCtx → α) : mkRoughCtx k = k stdRoughCtx := by
  rw [stdRoughCtx_eq]; unfold mkRoughCtx
  rw [forcePatList_eq]
  repeat rw [forceNat_eq]
  repeat rw [forceSpreadList_eq]
  repeat rw [forceNat_eq]
  repeat rw [mkGrpCtx_eq]
  repeat rw [forceShift_eq]
  rfl

theorem subF_lt {F W : ℕ} : (F &&& allBits W) < 2 ^ W := by
  rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

theorem slice_streamF {F W0 off W k : ℕ} (hoff4 : 4 ∣ off) (hW4 : 4 ∣ W) (hW : off + W ≤ W0) (hk : k < 4) :
    let v := packW 4 (W0 / 4) (streamF F W0 k)
    ((v >>> off) &&& allBits W) = packW 4 (W / 4) (streamF ((F >>> off) &&& allBits W) W k) := by
  intro v
  have hlt1 : ∀ m < W0 / 4, streamF F W0 k m < 2 ^ 4 := fun m _ => by unfold streamF; split_ifs <;> decide
  have hlt2 : ∀ m < W / 4, streamF ((F >>> off) &&& allBits W) W k m < 2 ^ 4 := fun m _ => by
    unfold streamF; split_ifs <;> decide
  have hoff_eq : off = 4 * (off / 4) := (Nat.mul_div_cancel' hoff4).symm
  have hW_eq : W = 4 * (W / 4) := (Nat.mul_div_cancel' hW4).symm
  apply Nat.eq_of_testBit_eq; intro i
  conv_lhs => rw [allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < W
  · simp only [hi, decide_true, Bool.and_true]
    have hq1 : off / 4 + i / 4 < W0 / 4 := by omega
    have hq2 : i / 4 < W / 4 := by omega
    have hidx1 : off + i = 4 * (off / 4 + i / 4) + i % 4 := by omega
    have hidx2 : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
    have htb1 : v.testBit (off + i) = (streamF F W0 k (off / 4 + i / 4)).testBit (i % 4) := by
      dsimp only [v]
      rw [hidx1, ← packW_get (w := 4) (L := W0 / 4) hq1 hlt1, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one]
      have : i % 4 < 4 := Nat.mod_lt i (by decide); simp [this]
    have htb2 : (packW 4 (W / 4) (streamF ((F >>> off) &&& allBits W) W k)).testBit i =
        (streamF ((F >>> off) &&& allBits W) W k (i / 4)).testBit (i % 4) := by
      conv_lhs => rw [hidx2]
      rw [← packW_get (w := 4) (L := W / 4) hq2 hlt2, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one]
      have : i % 4 < 4 := Nat.mod_lt i (by decide); simp [this]
    rw [htb1, htb2]
    congr 1; unfold streamF
    have hltW : 4 * (i / 4) + k < W := by omega
    have hltW0 : 4 * (off / 4 + i / 4) + k < W0 := by omega
    rw [allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hltW, Bool.and_true, show off + (4 * (i / 4) + k) = 4 * (off / 4 + i / 4) + k by omega]
    simp [hltW, hltW0]
  · simp only [hi, decide_false, Bool.and_false]
    have hge : 4 * (W / 4) ≤ i := by omega
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (packW_lt hlt2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hge))).symm

theorem slice_streamF_hi {F W0 off W k : ℕ} (hoff4 : 4 ∣ off) (hW4 : 4 ∣ W) (hW : off + W = W0) (hk : k < 4) :
    let v := packW 4 (W0 / 4) (streamF F W0 k)
    (v >>> off) = packW 4 (W / 4) (streamF ((F >>> off) &&& allBits W) W k) := by
  intro v
  have hlt1 : ∀ m < W0 / 4, streamF F W0 k m < 2 ^ 4 := fun m _ => by unfold streamF; split_ifs <;> decide
  have hv_lt : v >>> off < 2 ^ W := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, show off + W = 4 * (W0 / 4) by omega]
    exact packW_lt hlt1
  have hand : (v >>> off) &&& allBits W = v >>> off := by
    rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv_lt]
  rw [← hand]
  exact slice_streamF hoff4 hW4 (le_of_eq hW) hk


theorem packW_shl_mod_mersenne {L sh : ℕ} {f : ℕ → ℕ}
    (hL0 : 0 < L) (hsh : sh < L) (hf : ∀ k < L, f k < 2 ^ 16) :
    (packW 16 L f <<< (16 * sh)) % (2 ^ (16 * L) - 1) =
      packW 16 L (fun k => f ((k + L - sh) % L)) % (2 ^ (16 * L) - 1) := by
  have hrot := rot16_packW hsh hf
  rw [← hrot]; unfold rot16; dsimp only
  set x := packW 16 L f
  set A := 16 * (L - sh)
  set B := 16 * sh
  have hAB : A + B = 16 * L := by dsimp only [A, B]; omega
  have hsplit : x = (x &&& (2 ^ A - 1)) + (x >>> A) * 2 ^ A := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.add_comm, mul_comm]
    exact (Nat.div_add_mod x (2 ^ A)).symm
  change (x <<< B) % (2 ^ (16 * L) - 1) = (((x &&& (2 ^ A - 1)) <<< B) + (x >>> A)) % (2 ^ (16 * L) - 1)
  have hM : 2 ^ (16 * L) % (2 ^ (16 * L) - 1) = 1 := by
    have h4 : 4 ≤ 2 ^ (16 * L) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (16 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsp : 2 ^ (16 * L) = 1 + (2 ^ (16 * L) - 1) * 1 := by omega
    conv_lhs => arg 1; rw [hsp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  conv_lhs => rw [hsplit]
  simp only [Nat.shiftLeft_eq]
  rw [Nat.add_mul, mul_assoc, ← pow_add, hAB, Nat.add_mod, Nat.mul_mod (x >>> A), hM, mul_one,
      Nat.mod_mod, ← Nat.add_mod]

theorem modSh_packW {L sh x : ℕ} {f : ℕ → ℕ}
    (hL0 : 0 < L) (hsh : sh < L)
    (hx : x % (2 ^ (16 * L) - 1) = packW 16 L f % (2 ^ (16 * L) - 1))
    (hf : ∀ k < L, f k < 2 ^ 16 - 1) :
    modSh (16 * sh) (2 ^ (16 * L) - 1) x = packW 16 L (fun k => f ((k + L - sh) % L)) := by
  unfold modSh
  change (x <<< (16 * sh)) % (2 ^ (16 * L) - 1) = _
  rw [Nat.shiftLeft_eq, Nat.mul_mod, hx, ← Nat.mul_mod, ← Nat.shiftLeft_eq]
  rw [packW_shl_mod_mersenne hL0 hsh (fun k hk => lt_trans (hf k hk) (by decide))]
  have h1 := packW_mod_mersenne (w := 16) (q := L) (M := 1) hL0 (by decide)
    (f := fun k => f ((k + L - sh) % L)) (fun k hk => by simpa using hf _ (Nat.mod_lt _ hL0))
  have h2 : packW 16 (L * 1) (fun k => f ((k + L - sh) % L)) = packW 16 L (fun k => f ((k + L - sh) % L)) := by rw [Nat.mul_one]
  have h3 : (fun k => ∑ t ∈ Finset.range 1, f ((k + L * t + L - sh) % L)) = (fun k => f ((k + L - sh) % L)) := by ext k; simp
  rwa [h2, h3] at h1

theorem packW_concat {w A B : ℕ} {f : ℕ → ℕ} :
    packW w A f + (packW w B (fun i => f (A + i)) <<< (w * A)) = packW w (A + B) f := by
  unfold packW; rw [Finset.sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul]; ring

theorem packW_concat2 {L : ℕ} {f : ℕ → ℕ} :
    Nat.add (packW 16 L (fun k => f k)) (Nat.shiftLeft (packW 16 L (fun k => f (L + k))) (Nat.mul 16 L)) =
      packW 16 (2 * L) f := by
  change packW 16 L f + (packW 16 L (fun k => f (L + k)) <<< (16 * L)) = _
  rw [packW_concat, show L + L = 2 * L by ring]

theorem packW_concat4 {L : ℕ} {f : ℕ → ℕ} :
    Nat.add (Nat.add (packW 16 L (fun k => f k)) (Nat.shiftLeft (packW 16 L (fun k => f (L + k))) (Nat.mul 16 L)))
      (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (2 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (3 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))) =
      packW 16 (4 * L) f := by
  have h01 := packW_concat2 (L := L) (f := f)
  have h23 : Nat.add (packW 16 L (fun k => f (2 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (3 * L + k))) (Nat.mul 16 L)) =
      packW 16 (2 * L) (fun i => f (2 * L + i)) := by
    have h := packW_concat2 (L := L) (f := fun i => f (2 * L + i))
    simpa [show ∀ k, 2 * L + (L + k) = 3 * L + k from fun k => by ring] using h
  rw [h01, h23]
  change packW 16 (2 * L) f + (packW 16 (2 * L) (fun i => f (2 * L + i)) <<< (2 * (16 * L))) = _
  rw [show 2 * (16 * L) = 16 * (2 * L) by ring, packW_concat, show 2 * L + 2 * L = 4 * L by ring]

theorem packW_concat8 {L : ℕ} {f : ℕ → ℕ} :
    Nat.add
      (Nat.add (Nat.add (packW 16 L (fun k => f k)) (Nat.shiftLeft (packW 16 L (fun k => f (L + k))) (Nat.mul 16 L)))
        (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (2 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (3 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
      (Nat.shiftLeft
        (Nat.add (Nat.add (packW 16 L (fun k => f (4 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (5 * L + k))) (Nat.mul 16 L)))
          (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (6 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (7 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
        (Nat.mul 4 (Nat.mul 16 L))) =
      packW 16 (8 * L) f := by
  have h03 := packW_concat4 (L := L) (f := f)
  have h47 : Nat.add (Nat.add (packW 16 L (fun k => f (4 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (5 * L + k))) (Nat.mul 16 L)))
      (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (6 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (7 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))) =
      packW 16 (4 * L) (fun i => f (4 * L + i)) := by
    have h := packW_concat4 (L := L) (f := fun i => f (4 * L + i))
    simpa [show ∀ k, 4 * L + (L + k) = 5 * L + k from fun k => by ring,
           show ∀ k, 4 * L + (2 * L + k) = 6 * L + k from fun k => by ring,
           show ∀ k, 4 * L + (3 * L + k) = 7 * L + k from fun k => by ring] using h
  rw [h03, h47]
  change packW 16 (4 * L) f + (packW 16 (4 * L) (fun i => f (4 * L + i)) <<< (4 * (16 * L))) = _
  rw [show 4 * (16 * L) = 16 * (4 * L) by ring, packW_concat, show 4 * L + 4 * L = 8 * L by ring]

theorem packW_concat16 {L : ℕ} {f : ℕ → ℕ} :
    Nat.add
      (Nat.add
        (Nat.add (Nat.add (packW 16 L (fun k => f k)) (Nat.shiftLeft (packW 16 L (fun k => f (L + k))) (Nat.mul 16 L)))
          (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (2 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (3 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
        (Nat.shiftLeft
          (Nat.add (Nat.add (packW 16 L (fun k => f (4 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (5 * L + k))) (Nat.mul 16 L)))
            (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (6 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (7 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
          (Nat.mul 4 (Nat.mul 16 L))))
      (Nat.shiftLeft
        (Nat.add
          (Nat.add (Nat.add (packW 16 L (fun k => f (8 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (9 * L + k))) (Nat.mul 16 L)))
            (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (10 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (11 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
          (Nat.shiftLeft
            (Nat.add (Nat.add (packW 16 L (fun k => f (12 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (13 * L + k))) (Nat.mul 16 L)))
              (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (14 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (15 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
            (Nat.mul 4 (Nat.mul 16 L))))
        (Nat.mul 8 (Nat.mul 16 L))) =
      packW 16 (16 * L) f := by
  have h07 := packW_concat8 (L := L) (f := f)
  have h815 : Nat.add
      (Nat.add (Nat.add (packW 16 L (fun k => f (8 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (9 * L + k))) (Nat.mul 16 L)))
        (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (10 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (11 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
      (Nat.shiftLeft
        (Nat.add (Nat.add (packW 16 L (fun k => f (12 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (13 * L + k))) (Nat.mul 16 L)))
          (Nat.shiftLeft (Nat.add (packW 16 L (fun k => f (14 * L + k))) (Nat.shiftLeft (packW 16 L (fun k => f (15 * L + k))) (Nat.mul 16 L))) (Nat.mul 2 (Nat.mul 16 L))))
        (Nat.mul 4 (Nat.mul 16 L))) =
      packW 16 (8 * L) (fun i => f (8 * L + i)) := by
    have h := packW_concat8 (L := L) (f := fun i => f (8 * L + i))
    simpa [show ∀ k, 8 * L + (L + k) = 9 * L + k from fun k => by ring,
           show ∀ k, 8 * L + (2 * L + k) = 10 * L + k from fun k => by ring,
           show ∀ k, 8 * L + (3 * L + k) = 11 * L + k from fun k => by ring,
           show ∀ k, 8 * L + (4 * L + k) = 12 * L + k from fun k => by ring,
           show ∀ k, 8 * L + (5 * L + k) = 13 * L + k from fun k => by ring,
           show ∀ k, 8 * L + (6 * L + k) = 14 * L + k from fun k => by ring,
           show ∀ k, 8 * L + (7 * L + k) = 15 * L + k from fun k => by ring] using h
  rw [h07, h815]
  change packW 16 (8 * L) f + (packW 16 (8 * L) (fun i => f (8 * L + i)) <<< (8 * (16 * L))) = _
  rw [show 8 * (16 * L) = 16 * (8 * L) by ring, packW_concat, show 8 * L + 8 * L = 16 * L by ring]

private theorem shQGen_l1 {q o s : ℕ} (hL : lOf q = 1) : Nat.mul 16 (shQGen q o s) = 0 := by
  unfold shQGen; rw [hL, Nat.mod_one]

theorem q8Fused_eq (S : ℕ) (u : U16) : q8Fused u = stage2Fused (mkQCtxF 8 id) S u := by
  have hsh0 : Nat.mod (Nat.mul (invStep (gOf 8) (lOf 8)) (Nat.div (Nat.mul 3 S) (gOf 8))) (lOf 8) = 0 := Nat.mod_one _
  have hms : ∀ o s, Nat.mul 16 (shQGen 8 o s) = 0 := fun _ _ => shQGen_l1 rfl
  unfold stage2Fused mkQCtxF; simp only [forceNat_eq, id_eq]; rw [hsh0]; unfold q8Fused modSh shAdd4
  simp only [forceNat_eq, show gOf 8 = 8 from rfl, show lOf 8 = 1 from rfl, hms,
    show ∀ x, Nat.shiftLeft x 0 = x from fun _ => Nat.shiftLeft_zero]; rfl

theorem q12Fused_eq (S : ℕ) (u : U16) : q12Fused u = stage2Fused (mkQCtxF 12 id) S u := by
  have hsh0 : Nat.mod (Nat.mul (invStep (gOf 12) (lOf 12)) (Nat.div (Nat.mul 3 S) (gOf 12))) (lOf 12) = 0 := Nat.mod_one _
  have hms : ∀ o s, Nat.mul 16 (shQGen 12 o s) = 0 := fun _ _ => shQGen_l1 rfl
  unfold stage2Fused mkQCtxF; simp only [forceNat_eq, id_eq]; rw [hsh0]; unfold q12Fused modSh shAdd4
  simp only [forceNat_eq, show gOf 12 = 12 from rfl, show lOf 12 = 1 from rfl, hms,
    show ∀ x, Nat.shiftLeft x 0 = x from fun _ => Nat.shiftLeft_zero]; rfl

theorem q16Fused_eq (S : ℕ) (u : U16) : q16Fused u = stage2Fused (mkQCtxF 16 id) S u := by
  have hsh0 : Nat.mod (Nat.mul (invStep (gOf 16) (lOf 16)) (Nat.div (Nat.mul 3 S) (gOf 16))) (lOf 16) = 0 := Nat.mod_one _
  have hms : ∀ o s, Nat.mul 16 (shQGen 16 o s) = 0 := fun _ _ => shQGen_l1 rfl
  unfold stage2Fused mkQCtxF; simp only [forceNat_eq, id_eq]; rw [hsh0]; unfold q16Fused modSh shAdd2
  simp only [forceNat_eq, show gOf 16 = 16 from rfl, show lOf 16 = 1 from rfl, hms,
    show ∀ x, Nat.shiftLeft x 0 = x from fun _ => Nat.shiftLeft_zero]; rfl

theorem q24Fused_eq (S : ℕ) (u : U16) : q24Fused u = stage2Fused (mkQCtxF 24 id) S u := by
  have hsh0 : Nat.mod (Nat.mul (invStep (gOf 24) (lOf 24)) (Nat.div (Nat.mul 3 S) (gOf 24))) (lOf 24) = 0 := Nat.mod_one _
  have hms : ∀ o s, Nat.mul 16 (shQGen 24 o s) = 0 := fun _ _ => shQGen_l1 rfl
  unfold stage2Fused mkQCtxF; simp only [forceNat_eq, id_eq]; rw [hsh0]; unfold q24Fused modSh shAdd2
  simp only [forceNat_eq, show gOf 24 = 24 from rfl, show lOf 24 = 1 from rfl, hms,
    show ∀ x, Nat.shiftLeft x 0 = x from fun _ => Nat.shiftLeft_zero]; rfl

theorem q48Fused_eq (S : ℕ) (u : U16) : q48Fused u = stage2Fused (mkQCtxF 48 id) S u := by
  have hsh0 : Nat.mod (Nat.mul (invStep (gOf 48) (lOf 48)) (Nat.div (Nat.mul 3 S) (gOf 48))) (lOf 48) = 0 := Nat.mod_one _
  have hms : ∀ o s, Nat.mul 16 (shQGen 48 o s) = 0 := fun _ _ => shQGen_l1 rfl
  unfold stage2Fused mkQCtxF; simp only [forceNat_eq, id_eq]; rw [hsh0]; unfold q48Fused modSh
  simp only [forceNat_eq, show gOf 48 = 48 from rfl, show lOf 48 = 1 from rfl, hms,
    show ∀ x, Nat.shiftLeft x 0 = x from fun _ => Nat.shiftLeft_zero]; rfl

theorem testBit_add_shl {a b n i : ℕ} (ha : a < 2 ^ n) :
    (a + (b <<< n)).testBit i = if i < n then a.testBit i else b.testBit (i - n) := by
  rw [Nat.shiftLeft_eq]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : i < n
  · simp only [h, ite_true]
    have hsplit : n = i + (n - i) := by omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hdiv : (a + b * 2 ^ n) / 2 ^ i = a / 2 ^ i + b * 2 ^ (n - i) := by
      conv_lhs => rw [hsplit]
      rw [pow_add, ← mul_assoc, mul_comm b (2 ^ i), mul_assoc, Nat.add_mul_div_left _ _ hpos]
    have h2 : 2 ∣ 2 ^ (n - i) := dvd_pow_self 2 (by omega)
    obtain ⟨c, hc⟩ := h2
    rw [hdiv, hc, ← mul_assoc, mul_comm b 2, mul_assoc, Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two,
        Nat.add_mul_mod_self_left]
  · simp only [h, ite_false]
    have hsplit : i = n + (i - n) := by omega
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hdiv : (a + b * 2 ^ n) / 2 ^ i = b / 2 ^ (i - n) := by
      conv_lhs => rw [hsplit]
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
          Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

theorem subCount16_append2M {F0 F1 m off s k : ℕ} (hF0 : F0 < 2 ^ 1048576)
    (hm0 : 0 < m) (hoff : off < 4) (hs : s < 4) (hk : k < m) :
    subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s k =
      subCount16 F0 1048576 m off s k + subCount16 F1 1048576 m off s ((k + m - 65536 % m) % m) := by
  unfold subCount16
  set P := fun j => (F0 + (F1 <<< 1048576)).testBit j = true ∧ j % (16 * m) = 16 * k + 4 * s + off
  have hsplit : (Finset.range 2097152).filter P =
      (Finset.range 1048576).filter P ∪ ((Finset.range 1048576).image (· + 1048576)).filter P := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hP⟩
      by_cases h : j < 1048576
      · exact Or.inl ⟨h, hP⟩
      · exact Or.inr ⟨⟨j - 1048576, by omega, by omega⟩, hP⟩
    · rintro (⟨h, hP⟩ | ⟨⟨j1, hj1, rfl⟩, hP⟩)
      · exact ⟨by omega, hP⟩
      · exact ⟨by omega, hP⟩
  have hdisj : Disjoint ((Finset.range 1048576).filter P) (((Finset.range 1048576).image (· + 1048576)).filter P) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    obtain ⟨j1, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hc0 : ((Finset.range 1048576).filter P).card =
      ((Finset.range 1048576).filter fun j => F0.testBit j = true ∧ j % (16 * m) = 16 * k + 4 * s + off).card := by
    apply congrArg Finset.card; ext j; simp only [Finset.mem_filter, Finset.mem_range, P]
    constructor
    · rintro ⟨hj, htb, hm⟩; rw [testBit_add_shl hF0, if_pos hj] at htb; exact ⟨hj, htb, hm⟩
    · rintro ⟨hj, htb, hm⟩; rw [testBit_add_shl hF0, if_pos hj]; exact ⟨hj, htb, hm⟩
  have hc1 : (((Finset.range 1048576).image (· + 1048576)).filter P).card =
      ((Finset.range 1048576).filter fun j => F1.testBit j = true ∧ j % (16 * m) = 16 * ((k + m - 65536 % m) % m) + 4 * s + off).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    apply congrArg Finset.card; ext j; simp only [Finset.mem_filter, Finset.mem_range, P]
    have hsh : 65536 % m < m := Nat.mod_lt _ hm0
    have h1048 : 1048576 % (16 * m) = 16 * (65536 % m) := by
      rw [show (1048576 : ℕ) = 16 * 65536 by decide, Nat.mul_mod_mul_left]
    have hmod_iff : (j + 1048576) % (16 * m) = 16 * k + 4 * s + off ↔
        j % (16 * m) = 16 * ((k + m - 65536 % m) % m) + 4 * s + off := by
      have h16m : 0 < 16 * m := by omega
      have hlt1 : 16 * k + 4 * s + off < 16 * m := by omega
      have hlt2 : 16 * ((k + m - 65536 % m) % m) + 4 * s + off < 16 * m := by
        have := Nat.mod_lt (k + m - 65536 % m) hm0; omega
      have hsum_k : ((k + m - 65536 % m) % m + 65536 % m) % m = k := by
        rw [Nat.mod_add_mod, show k + m - 65536 % m + 65536 % m = k + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      constructor
      · intro h
        have h16 : (j + 1048576) % 16 = j % 16 := by
          rw [show (1048576 : ℕ) = 16 * 65536 by decide, Nat.add_mul_mod_self_left]
        have hj16 : j % 16 = 4 * s + off := by
          have : (j + 1048576) % 16 = ((j + 1048576) % (16 * m)) % 16 :=
            (Nat.mod_mod_of_dvd _ (dvd_mul_right 16 m)).symm
          rw [← h16, this, h, add_assoc, add_comm (16 * k), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        set q := (j % (16 * m)) / 16
        have hqm : q < m := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr (by rw [Nat.mul_comm m 16]; exact Nat.mod_lt j h16m)
        have hj_eq : j % (16 * m) = 16 * q + (4 * s + off) := by
          have hrem : (j % (16 * m)) % 16 = 4 * s + off := by
            rw [Nat.mod_mod_of_dvd j (dvd_mul_right 16 m)]; exact hj16
          have := Nat.div_add_mod (j % (16 * m)) 16; omega
        have hmod_q : (q + 65536 % m) % m = k := by
          have h2 : (j + 1048576) % (16 * m) = (16 * (q + 65536 % m) + (4 * s + off)) % (16 * m) := by
            rw [Nat.add_mod, h1048, hj_eq]; apply congrArg (· % (16 * m)); ring
          have h3 : (16 * (q + 65536 % m) + (4 * s + off)) % (16 * m) =
              16 * ((q + 65536 % m) % m) + (4 * s + off) := by
            have hd := Nat.div_add_mod (q + 65536 % m) m
            have hl : 16 * ((q + 65536 % m) % m) + (4 * s + off) < 16 * m := by
              have := Nat.mod_lt (q + 65536 % m) hm0; omega
            have hsp : 16 * (q + 65536 % m) + (4 * s + off) =
                (16 * ((q + 65536 % m) % m) + (4 * s + off)) + (16 * m) * ((q + 65536 % m) / m) := by
              calc 16 * (q + 65536 % m) + (4 * s + off)
                  = 16 * (m * ((q + 65536 % m) / m) + (q + 65536 % m) % m) + (4 * s + off) := by rw [hd]
                _ = (16 * ((q + 65536 % m) % m) + (4 * s + off)) + (16 * m) * ((q + 65536 % m) / m) := by ring
            rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
          rw [h2, h3] at h; omega
        have hq_eq : q = (k + m - 65536 % m) % m := by
          have hq1 : (q + m) % m = q := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hqm]
          have hq2 : ((q + 65536 % m) % m + m - 65536 % m) % m = q := by
            by_cases hlt : q + 65536 % m < m
            · rw [Nat.mod_eq_of_lt hlt, show q + 65536 % m + m - 65536 % m = q + m by omega, hq1]
            · have : (q + 65536 % m) % m = q + 65536 % m - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this, show q + 65536 % m - m + m - 65536 % m = q by omega, Nat.mod_eq_of_lt hqm]
          rw [hmod_q] at hq2; exact hq2.symm
        rw [hj_eq, hq_eq]; omega
      · intro h
        rw [Nat.add_mod, h, h1048]
        have hd := Nat.div_add_mod ((k + m - 65536 % m) % m + 65536 % m) m
        have hsp : 16 * ((k + m - 65536 % m) % m) + 4 * s + off + 16 * (65536 % m) =
            (16 * k + 4 * s + off) + (16 * m) * (((k + m - 65536 % m) % m + 65536 % m) / m) := by
          rw [hsum_k] at hd
          have : 16 * ((k + m - 65536 % m) % m + 65536 % m) =
              16 * (m * (((k + m - 65536 % m) % m + 65536 % m) / m) + k) := by rw [hd]
          linarith
        rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
    constructor
    · rintro ⟨hj, htb, hm⟩
      rw [testBit_add_shl hF0, if_neg (by omega), Nat.add_sub_cancel] at htb
      exact ⟨hj, htb, hmod_iff.mp hm⟩
    · rintro ⟨hj, htb, hm⟩
      rw [testBit_add_shl hF0, if_neg (by omega), Nat.add_sub_cancel]
      exact ⟨hj, htb, hmod_iff.mpr hm⟩
  rw [hc0, hc1]

theorem rot16_mod_mersenne_dvd {L M sh x : ℕ} (hdvd : L ∣ M) (hsh : sh < M) (hx : x < 2 ^ (16 * M)) :
    rot16 (16 * sh, 16 * (M - sh), 2 ^ (16 * (M - sh)) - 1) x % (2 ^ (16 * L) - 1) =
      (x * 2 ^ (16 * sh)) % (2 ^ (16 * L) - 1) := by
  have h16 : (16 * L) ∣ (16 * M) := Nat.mul_dvd_mul_left 16 hdvd
  have hmd : (2 ^ (16 * L) - 1) ∣ (2 ^ (16 * M) - 1) := by
    obtain ⟨k, hk⟩ := hdvd
    have : 16 * M = (16 * L) * k := by rw [hk]; ring
    rw [this]; clear this hk h16
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add]
      have h1 : 1 ≤ 2 ^ (16 * L * k) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (16 * L) := Nat.one_le_pow _ _ (by decide)
      have hsp : 2 ^ (16 * L * k) * 2 ^ (16 * L) - 1 = (2 ^ (16 * L * k) - 1) * 2 ^ (16 * L) + (2 ^ (16 * L) - 1) := by
        rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ (16 * L)) h1; omega
      rw [hsp]; exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
  unfold rot16; dsimp only
  set s1 := 16 * sh; set s2 := 16 * (M - sh)
  have hs12 : s2 + s1 = 16 * M := by dsimp only [s1, s2]; omega
  set lo := x % 2 ^ s2; set hi := x / 2 ^ s2
  have hlo : (Nat.land x (2 ^ s2 - 1)) = lo := by
    change x &&& (2 ^ s2 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod x s2
  have hhi : Nat.shiftRight x s2 = hi := Nat.shiftRight_eq_div_pow x s2
  have hx_eq : x = lo + hi * 2 ^ s2 := by have := Nat.div_add_mod x (2 ^ s2); dsimp only [lo, hi]; linarith
  have h1le : 1 ≤ 2 ^ (16 * M) := Nat.one_le_pow _ _ (by decide)
  have hmul : x * 2 ^ s1 = (lo * 2 ^ s1 + hi) + hi * (2 ^ (16 * M) - 1) := by
    have hpow : 2 ^ s2 * 2 ^ s1 = 2 ^ (16 * M) := by rw [← pow_add, hs12]
    have h2 : hi * (2 ^ (16 * M) - 1) + hi = hi * 2 ^ (16 * M) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right hi h1le)]
    calc x * 2 ^ s1 = lo * 2 ^ s1 + hi * (2 ^ s2 * 2 ^ s1) := by rw [hx_eq, add_mul, mul_assoc]
      _ = lo * 2 ^ s1 + hi * 2 ^ (16 * M) := by rw [hpow]
      _ = (lo * 2 ^ s1 + hi) + hi * (2 ^ (16 * M) - 1) := by omega
  change (((Nat.land x (2 ^ s2 - 1)) <<< s1) + Nat.shiftRight x s2) % (2 ^ (16 * L) - 1) = _
  rw [hlo, hhi, Nat.shiftLeft_eq, hmul]
  obtain ⟨c, hc⟩ := hmd
  rw [hc, show hi * ((2 ^ (16 * L) - 1) * c) = (2 ^ (16 * L) - 1) * (hi * c) by ring,
      Nat.add_mul_mod_self_left]

theorem pow2_mod_mersenne (L k : ℕ) (hL : 0 < L) :
    2 ^ (16 * k) % (2 ^ (16 * L) - 1) = 2 ^ (16 * (k % L)) % (2 ^ (16 * L) - 1) := by
  have h1 : 2 ^ (16 * L) % (2 ^ (16 * L) - 1) = 1 % (2 ^ (16 * L) - 1) := by
    have hge : 1 ≤ 2 ^ (16 * L) := Nat.one_le_pow _ _ (by decide)
    conv_lhs => arg 1; rw [show 2 ^ (16 * L) = 1 + (2 ^ (16 * L) - 1) * 1 by omega]
    rw [Nat.add_mul_mod_self_left]
  have hd := Nat.div_add_mod k L
  have hsp : 2 ^ (16 * k) = (2 ^ (16 * L)) ^ (k / L) * 2 ^ (16 * (k % L)) := by
    rw [← pow_mul, ← pow_add, show 16 * L * (k / L) + 16 * (k % L) = 16 * (L * (k / L) + k % L) by ring, hd]
  rw [hsp, Nat.mul_mod, Nat.pow_mod, h1, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, Nat.one_mul]

theorem stage2_sub_eq_2M {F0 F1 P m off s : ℕ} (hF0 : F0 < 2 ^ 1048576)
    (hm0 : 0 < m) (hP0 : 0 < P) (h16m : (16 * m) ∣ P) (hPle : P ≤ 262144) (hWP : 1048576 ≤ 14 * P)
    (hsub : ∀ k < m, subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s k < 2 ^ 16 - 1)
    (hoff : off < 4) (hs : s < 4) :
    (((packW 4 (P / 4) (folded4 F0 1048576 P off) >>> (4 * s)) &&& repK 14 15 16) +
      rot16 (mkRot2M P) (((packW 4 (P / 4) (folded4 F1 1048576 P off) >>> (4 * s)) &&& repK 14 15 16))) % (2 ^ (16 * m) - 1) =
      packW 16 m (subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s) := by
  have hP16 : 16 ∣ P := dvd_trans (dvd_mul_right 16 m) h16m
  have hP4 : 4 ∣ P := dvd_trans (by decide : 4 ∣ 16) hP16
  set M := P / 16
  obtain ⟨Q, hPQ⟩ := h16m
  have hM_eq : M = m * Q := by
    dsimp only [M]; rw [hPQ, show 16 * m * Q = 16 * (m * Q) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hM0 : 0 < M := by omega
  have hmM : m ∣ M := ⟨Q, hM_eq⟩
  have hsub0 : ∀ k < m, subCount16 F0 1048576 m off s k < 2 ^ 16 - 1 := fun k hk => by
    have := subCount16_append2M (F1 := F1) hF0 hm0 hoff hs hk; have := hsub k hk; omega
  have hsub1 : ∀ k < m, subCount16 F1 1048576 m off s k < 2 ^ 16 - 1 := fun k hk => by
    set k' := (k + 65536 % m) % m
    have hk' : k' < m := Nat.mod_lt _ hm0
    have hback : (k' + m - 65536 % m) % m = k := by
      have hsh : 65536 % m < m := Nat.mod_lt _ hm0
      dsimp only [k']
      by_cases hlt : k + 65536 % m < m
      · rw [Nat.mod_eq_of_lt hlt, show k + 65536 % m + m - 65536 % m = k + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hmod : (k + 65536 % m) % m = k + 65536 % m - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show k + 65536 % m - m + m - 65536 % m = k by omega, Nat.mod_eq_of_lt hk]
    have h1 := subCount16_append2M (F1 := F1) hF0 hm0 hoff hs hk'
    rw [hback] at h1; have := hsub k' hk'; omega
  have hg1 : ∀ r < P / 4, folded4 F1 1048576 P off r < 16 := fun r hr =>
    lt_of_le_of_lt (folded4_le hP4 hP0 hoff hr hWP) (by decide)
  have hu1_eq : ((packW 4 (P / 4) (folded4 F1 1048576 P off) >>> (4 * s)) &&& repK 14 15 16) =
      packW 16 M (fun t => folded4 F1 1048576 P off (4 * t + s)) := mask16_sub hP16 hPle hs hg1
  have hu1_lt : ((packW 4 (P / 4) (folded4 F1 1048576 P off) >>> (4 * s)) &&& repK 14 15 16) < 2 ^ (16 * M) := by
    rw [hu1_eq]; exact packW_lt (w := 16) (L := M) (fun t ht => lt_trans (hg1 _ (by omega)) (by decide))
  have hmk : mkRot2M P = (16 * (65536 % M), 16 * (M - 65536 % M), 2 ^ (16 * (M - 65536 % M)) - 1) := by
    unfold mkRot2M; dsimp only; change (_, _, (1 <<< _) - 1) = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hrot_mod : rot16 (mkRot2M P) ((packW 4 (P / 4) (folded4 F1 1048576 P off) >>> (4 * s)) &&& repK 14 15 16) % (2 ^ (16 * m) - 1) =
      packW 16 m (fun k => subCount16 F1 1048576 m off s ((k + m - 65536 % m) % m)) % (2 ^ (16 * m) - 1) := by
    rw [hmk, rot16_mod_mersenne_dvd hmM (Nat.mod_lt _ hM0) hu1_lt,
        Nat.mul_mod, stage2_sub_eq_gen hm0 hP0 ⟨Q, hPQ⟩ hPle hWP hsub1 hoff hs,
        pow2_mod_mersenne m (65536 % M) hm0, Nat.mod_mod_of_dvd 65536 hmM, Nat.mul_mod_mod]
    have hlt_p : packW 16 m (subCount16 F1 1048576 m off s) < 2 ^ (16 * m) :=
      packW_lt (w := 16) (L := m) (fun k hk => lt_trans (hsub1 k hk) (by decide))
    rw [← rot16_mod_mersenne_dvd (dvd_refl m) (Nat.mod_lt _ hm0) hlt_p,
        rot16_packW (Nat.mod_lt _ hm0) (fun k hk => lt_trans (hsub1 k hk) (by decide))]
  rw [Nat.add_mod, stage2_sub_eq_gen hm0 hP0 ⟨Q, hPQ⟩ hPle hWP hsub0 hoff hs, hrot_mod,
      Nat.add_mod_mod, packW_add]
  have hfn_eq : packW 16 m (fun k => subCount16 F0 1048576 m off s k + subCount16 F1 1048576 m off s ((k + m - 65536 % m) % m)) =
      packW 16 m (subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s) := by
    unfold packW; refine Finset.sum_congr rfl fun k hk => congrArg (fun x => x * (2 ^ 16) ^ k) ?_
    exact (subCount16_append2M (F1 := F1) hF0 hm0 hoff hs (Finset.mem_range.mp hk)).symm
  rw [hfn_eq]
  have hlt_m : packW 16 m (subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s) < 2 ^ (16 * m) - 1 := by
    have h1 := packW_mod_mersenne (w := 16) (q := m) (M := 1) hm0 (by decide)
      (f := subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s)
      (fun k hk => by simpa using hsub k hk)
    have h2 : packW 16 (m * 1) (subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s) =
        packW 16 m (subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s) := by rw [Nat.mul_one]
    have h3 : (fun k => ∑ t ∈ Finset.range 1, subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s (k + m * t)) =
        subCount16 (F0 + (F1 <<< 1048576)) 2097152 m off s := by ext k; simp
    rw [h2, h3] at h1
    have hpos : 0 < 2 ^ (16 * m) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    rw [← h1]; exact Nat.mod_lt _ hpos
  exact Nat.mod_eq_of_lt hlt_m

theorem clsMeta_grp {c g : ℕ} (hc : c < 924) (hg : clsGrp c = g) :
    clsW c = grpW g ∧ clsFirst c = grpFirst g ∧ clsLast c = grpLast g := by
  have hmeta := natEvery_cover clsMetaCheck 924 0 clsMetaAll_ok c (Nat.zero_le _) (by omega)
  unfold clsMetaCheck at hmeta
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hmeta
  rw [hg] at hmeta
  exact ⟨hmeta.1.1.1.1.1.2, hmeta.1.1.1.1.2, hmeta.1.1.1.2⟩

def fLane (F W S g j : ℕ) : ℕ :=
  laneSurv F W S (laneQ g j) (j - laneOff g j)

theorem fLane_le (F W S g j : ℕ) : fLane F W S g j ≤ W := by
  unfold fLane laneSurv; exact survCount_le_W _ _ _ _ _

theorem fLane_eq_cls {F W S g c : ℕ} (hc : c < 924) (hg : clsGrp c = g) :
    fLane F W S g (clsLane c) = survCount F W S (clsQ c) (clsA c) := by
  have hmeta := natEvery_cover clsMetaCheck 924 0 clsMetaAll_ok c (Nat.zero_le _) (by omega)
  unfold clsMetaCheck at hmeta
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hmeta
  obtain ⟨_, ⟨⟨⟨hq_eq, hoff_eq⟩, _⟩, hres⟩⟩ := hmeta
  rw [hg] at hq_eq hoff_eq
  unfold fLane laneSurv; rw [hq_eq, hoff_eq]
  have hsub : clsLane c - clsQOff c = clsLaneInQ c := by unfold clsLane; omega
  rw [hsub, hres]

theorem qListSurv_packW_eq_fLane {F W S g : ℕ} (hL : qListLanes (grpQList g) = grpLen g) :
    packW 16 (qListLanes (grpQList g)) (qListSurv F W S (grpQList g)) =
      packW 16 (grpLen g) (fLane F W S g) := by
  rw [hL]; unfold packW
  refine Finset.sum_congr rfl fun j hj => congrArg (· * _) ?_
  have hj' : j < qListLanes (grpQList g) := hL.symm ▸ Finset.mem_range.mp hj
  simpa [fLane, laneQ, laneOff] using qListSurv_eq_laneSurv F W S (grpQList g) 0 j hj'

theorem fLane_lt16_of_qvalid {F W S P g j : ℕ} (h16S : 16 ∣ S)
    (hF5 : ∀ i < W, F.testBit i = true → ¬ 5 ∣ val6 0 (S + i))
    (hL : qListLanes (grpQList g) = grpLen g)
    (hqs : ∀ q ∈ grpQList g, QValidGen q P W) (hj : j < grpLen g) :
    fLane F W S g j < 2 ^ 16 := by
  have hj' : j < qListLanes (grpQList g) := hL.symm ▸ hj
  have hmem : ∀ (qs : List ℕ) (acc k : ℕ), k < qListLanes qs →
      qListQ qs k ∈ qs ∧ (acc + k) - qListOff qs acc k < qLanes (qListQ qs k) := by
    intro qs; induction qs with
    | nil => intro _ k hk; simp [qListLanes] at hk
    | cons q rest ih =>
      intro acc k hk; unfold qListQ qListOff
      by_cases h : k < qLanes q
      · simp only [h, ite_true]; exact ⟨List.mem_cons_self, by omega⟩
      · simp only [h, ite_false]; unfold qListLanes at hk
        obtain ⟨h1, h2⟩ := ih (acc + qLanes q) (k - qLanes q) (by omega)
        exact ⟨List.mem_cons_of_mem _ h1, by rwa [show acc + qLanes q + (k - qLanes q) = acc + k by omega] at h2⟩
  obtain ⟨hm, hlt⟩ := hmem (grpQList g) 0 j hj'
  rw [Nat.zero_add] at hlt
  exact survCount_lt_65536_of_not_dvd5 (hqs (laneQ g j) hm) h16S hlt hF5

theorem packW_qList_nil (F W S : ℕ) :
    packW 16 (qListLanes []) (qListSurv F W S []) = 0 := by simp [qListLanes, packW]

theorem add_nat_eq (a b : ℕ) : Nat.add a b = a + b := rfl

noncomputable def packW_flat (F W S : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [q], off => Nat.shiftLeft (packW 16 (qLanes q) (laneSurv F W S q)) off
  | q :: rest, off =>
    Nat.add (Nat.shiftLeft (packW 16 (qLanes q) (laneSurv F W S q)) off)
      (packW_flat F W S rest (off + 16 * qLanes q))

theorem packW_flat_eq (F W S : ℕ) : ∀ (qs : List ℕ) (off : ℕ),
    packW_flat F W S qs off = (packW 16 (qListLanes qs) (qListSurv F W S qs) <<< off) := by
  intro qs; induction qs with
  | nil => intro off; simp [packW_flat, qListLanes, packW]
  | cons q rest ih =>
    intro off; cases rest with
    | nil =>
      change Nat.shiftLeft (packW 16 (qLanes q) (laneSurv F W S q)) off = _
      rw [packW_qList_cons, packW_qList_nil, Nat.zero_shiftLeft, Nat.add_zero]; rfl
    | cons q2 rest2 =>
      change Nat.add (Nat.shiftLeft (packW 16 (qLanes q) (laneSurv F W S q)) off)
        (packW_flat F W S (q2 :: rest2) (off + 16 * qLanes q)) = _
      rw [packW_qList_cons, shiftLeft_add_distrib, shiftLeft_shiftLeft, Nat.add_comm (16 * qLanes q) off, ← ih]
      rfl

theorem packW_flat_zero (F W S q : ℕ) (qs : List ℕ) (hqs : qs ≠ []) :
    packW 16 (qListLanes (q :: qs)) (qListSurv F W S (q :: qs)) =
      Nat.add (packW 16 (qLanes q) (laneSurv F W S q))
        (packW_flat F W S qs (16 * qLanes q)) := by
  have h := (packW_flat_eq F W S (q :: qs) 0).symm
  rw [Nat.shiftLeft_zero] at h
  cases qs with
  | nil => exact absurd rfl hqs
  | cons q2 rest2 =>
    dsimp only [packW_flat] at h
    rwa [show Nat.shiftLeft (packW 16 (qLanes q) (laneSurv F W S q)) 0 =
        packW 16 (qLanes q) (laneSurv F W S q) from Nat.shiftLeft_zero, Nat.zero_add] at h

theorem not_dvd5_of_rough {F W S : ℕ}
    (hF : ∀ j < W, F.testBit j = true ↔ cutoff < (val6 0 (S + j)).minFac) :
    ∀ j < W, F.testBit j = true → ¬ 5 ∣ val6 0 (S + j) := fun j hj htb hd5 => by
  have hgt := (hF j hj).mp htb
  have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hd5
  unfold cutoff at hgt; omega

theorem match_option_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : Option.bind x f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with | none => cases h | some a => exact ⟨a, rfl, h⟩

theorem clsGrp_lt6 {c : ℕ} (hc : c < 924) : clsGrp c < 6 := by
  have hmeta := natEvery_cover clsMetaCheck 924 0 clsMetaAll_ok c (Nat.zero_le _) (by omega)
  unfold clsMetaCheck at hmeta
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hmeta
  exact hmeta.1.1.1.1.1.1.1.1

theorem grpState_congr {g S1 S2 P : ℕ} (h : S1 = S2) (hG : GrpState g S2 P) : GrpState g S1 P := h ▸ hG

theorem checkGrpK_sound {g d sh idx P : ℕ} {sc : SplCache} {k : SplCache → Bool}
    (hg : g < 6) (hLd : grpLen g ≤ 2 ^ d) (hd8 : d ≤ 8) (hsh : grpShSeg g = sh)
    (hS : grpW g * idx ≤ nBlk * blockLen) (hG : GrpState g (grpW g * idx) P) (hSC : SplCacheOK g sc)
    (hok : checkGrpK (mkSpreadList 32 128 d d) (repK 8 (allBits 30) 128)
      (repK d 0xffffffff 128) (repK d 0xffffffffffffffff 128)
      (grpLen g) sh (2 ^ sh - 1) (grpSpline g) (allBits (32 * grpLen g))
      (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen g)))
      (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen g)))
      (grpBandSc g) (grpFirst g) (grpLast g) P idx sc k = true) :
    ∃ sc', SplCacheOK g sc' ∧
      (grpFirst g ≤ idx → idx ≤ grpLast g → ∀ c < 924, clsGrp c = g → RoughAt c idx) ∧
      k sc' = true := by
  unfold checkGrpK at hok
  by_cases hrange : grpFirst g ≤ idx ∧ idx ≤ grpLast g
  · have hb : (Nat.ble (grpFirst g) idx && Nat.ble idx (grpLast g)) = true := by simp [Nat.ble_eq, hrange]
    rw [hb] at hok; simp only [ite_true] at hok
    have hki_lt : (Nat.sub idx (grpFirst g)) >>> sh < 999999 := by
      have hlast : grpLast g ≤ 254314 := (by decide : ∀ g < 6, grpLast g ≤ 254314) g hg
      change (idx - grpFirst g) >>> sh < 999999
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    cases href : refreshSpl (mkSpreadList 32 128 d d) (repK 8 (allBits 30) 128)
        (grpLen g) (grpSpline g) (allBits (32 * grpLen g))
        (Nat.land (repK 8 (Nat.shiftLeft 1 32) 128) (allBits (128 * grpLen g)))
        (Nat.shiftRight (Nat.sub idx (grpFirst g)) sh) sc with
    | none => rw [href] at hok; cases hok
    | some sc1 =>
      rw [href] at hok; dsimp only at hok
      obtain ⟨hSC1, hs1⟩ := refreshSpl_sound hLd hd8 hki_lt hSC href
      have hm_eq : 2 ^ sh - 1 = Nat.sub (Nat.shiftLeft 1 sh) 1 := by
        change 2 ^ sh - 1 = (1 <<< sh) - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
      cases hbc : bandCheckCached (repK d 0xffffffff 128) (repK d 0xffffffffffffffff 128) sh
          (Nat.land (repK 8 (Nat.shiftLeft 1 63) 128) (allBits (128 * grpLen g)))
          (grpBandSc g) P sc1.y0 sc1.dy (Nat.land (Nat.sub idx (grpFirst g)) (2 ^ sh - 1)) with
      | false => rw [hbc] at hok; cases hok
      | true =>
        rw [hbc] at hok; simp only [ite_true] at hok
        rw [hm_eq, ← hsh] at hbc
        have hband := bandCheckCached_sound hg hS hLd hd8 hG hSC1 (hsh.symm ▸ hs1) (hs1.symm ▸ hki_lt) hbc
        refine ⟨sc1, hSC1, fun _ _ c hc hcg => ?_, hok⟩
        obtain ⟨hW, hF, _⟩ := clsMeta_grp hc hcg
        have h := hband c hc hcg
        unfold RoughAt clsStep; rw [hW, hF, mul_assoc]; exact h
  · have hb : (Nat.ble (grpFirst g) idx && Nat.ble idx (grpLast g)) = false := by
      cases h : (Nat.ble (grpFirst g) idx && Nat.ble idx (grpLast g)) with
      | false => rfl | true => simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact absurd h hrange
    rw [hb] at hok; simp only [Bool.false_eq_true, ite_false] at hok
    exact ⟨sc, hSC, fun h1 h2 => absurd ⟨h1, h2⟩ hrange, hok⟩

end TA31D
