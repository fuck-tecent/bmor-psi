import Mathlib

namespace K64Inventory

abbrev Row := Fin 64 → Fin 64

-- Record both vertices visited in each alternating pair of steps.
def reach (f g : Row) : ℕ → Fin 64 → ℕ
  | 0, _ => 0
  | n+1, x => 2 ^ x.val ||| 2 ^ (f x).val ||| reach f g n (g (f x))

-- Any vertex whose bit is set has the initial vertex's color.
theorem readColor (f g : Row) (c : Fin 64 → Bool)
    (hf : ∀ v, c (f v) = c v) (hg : ∀ v, c (g v) = c v)
    (n : ℕ) (x y : Fin 64) (h : (reach f g n x).testBit y.val = true) : c y = c x := by
  induction n generalizing x with
  | zero => simp [reach] at h
  | succ n ih =>
    simp only [reach, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, Fin.val_inj] at h
    rcases h with (rfl | rfl) | h
    · rfl
    · exact hf x
    · exact (ih _ h).trans ((hg _).trans (hf _))

theorem allJoined (f g : Row) (hc : reach f g 32 0 = 2^64 - 1) :
    ∀ c : Fin 64 → Bool, (∀ v, c (f v) = c v) → (∀ v, c (g v) = c v) →
      ∀ u v, c u = c v := by
  intro c hf hg u v
  have h (x : Fin 64) : c x = c 0 :=
    readColor f g c hf hg 32 0 x (by rw [hc, Nat.testBit_two_pow_sub_one]; exact decide_eq_true x.isLt)
  exact (h u).trans (h v).symm

def X := fun i : ZMod 31 => Fin.ofNat 64 i.val
def Y := fun i : ZMod 31 => Fin.ofNat 64 (31 + i.val)
def tr := fun (d : ZMod 31) (v : Fin 64) =>
  if v.val < 31 then X ((v.val : ZMod 31) + d)
  else if v.val < 62 then Y ((v.val : ZMod 31) + d) else v
def D : Fin 64 → Fin 64 := ![31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,63,62]
def G : Fin 64 → Fin 64 := ![62,18,4,40,2,9,24,10,17,5,7,30,22,28,35,20,23,8,1,25,15,29,12,16,6,19,27,26,13,21,11,34,44,42,31,14,47,43,48,54,3,59,33,37,32,52,60,36,38,51,58,49,45,63,39,56,55,61,50,41,46,57,0,53]
def shifted := fun (d : ZMod 31) (v : Fin 64) => tr d (G (tr (-d) v))

def xCount (h : Row) := (Finset.univ.filter (fun i : ZMod 31 => (h (X i)).val < 31)).card

def yCount (h : Row) :=
  (Finset.univ.filter (fun i : ZMod 31 => 31 ≤ (h (Y i)).val ∧ (h (Y i)).val < 62)).card

def countDiff (h : Row) (d : ZMod 31) : ℕ :=
  ∑ x : ZMod 31, if h (X x) = Y (x+d) then 1 else 0

theorem xMem : ∀ v : Fin 64, (∃ y, v = X y) ↔ v.val < 31 := by decide +kernel
theorem yMem : ∀ v : Fin 64, (∃ y, v = Y y) ↔ 31 ≤ v.val ∧ v.val < 62 := by decide +kernel
theorem xInj : ∀ i j, X i = X j → i = j := by decide +kernel
theorem yInj : ∀ i j, Y i = Y j → i = j := by decide +kernel

-- Each row in this construction has one internal edge in each layer.
def valid (h : Row) : Prop :=
  (∀ i, h (h i) = i ∧ h i ≠ i) ∧ h 63 = X 0 ∧ (∃ t, h 62 = Y t) ∧
  (∀ i, (h (X i)).val < 31 →
     h (X i) = X (i+11) ∨ h (X i) = X (i-11)) ∧
  (∀ i, 31 ≤ (h (Y i)).val → (h (Y i)).val < 62 →
     h (Y i) = Y (i+5) ∨ h (Y i) = Y (i-5)) ∧
  xCount h = 2 ∧ yCount h = 2 ∧
  reach h D 32 0 = 2^64-1 ∧ ∀ d, reach h (shifted d) 32 0 = 2^64-1

-- Convert the computable certificates to the original coloring and counting conditions.
theorem fromRows (H : Fin 30 → Row) (hv : ∀ i, valid (H i))
    (hd : ∀ d : ZMod 31,
      if d = 0 ∨ d = 6 ∨ d = 21 then (∑ i, countDiff (H i) d) = 0
      else 3 ≤ (∑ i, countDiff (H i) d) ∧ (∑ i, countDiff (H i) d) ≤ 31) : (by
    classical
    exact
      let joined := fun f g : Fin 64 → Fin 64 =>
        ∀ c : Fin 64 → Bool, (∀ v, c (f v) = c v) → (∀ v, c (g v) = c v) →
          ∀ u v, c u = c v
      ∃ H : Fin 30 → Fin 64 → Fin 64,
        let ends := fun (i : Fin 30) (L : ZMod 31 → Fin 64) =>
          (Finset.univ.filter (fun x : ZMod 31 => ∃ y, H i (L x) = L y)).card
        let demand := fun d : ZMod 31 =>
          (Finset.univ.filter (fun z : Fin 30 × ZMod 31 =>
            H z.1 (X z.2) = Y (z.2 + d))).card
        (∀ i, Function.Involutive (H i) ∧ (∀ v, H i v ≠ v) ∧
          H i 63 = X 0 ∧ (∃ t, H i 62 = Y t) ∧
          ((ends i X = 0 ∧ ends i Y = 0) ∨ (ends i X = 2 ∧ ends i Y = 2)) ∧
          (∀ x y, H i (X x) = X y → y - x = 11 ∨ y - x = -11) ∧
          (∀ x y, H i (Y x) = Y y → y - x = 5 ∨ y - x = -5) ∧
          joined (H i) D ∧ ∀ d, joined (H i) (shifted d)) ∧
        (Finset.univ.filter (fun i : Fin 30 => ends i X = 0)).card ≤ 1 ∧
        ∀ d : ZMod 31, if d = 0 ∨ d = 6 ∨ d = 21 then demand d = 0
          else 3 ≤ demand d ∧ demand d ≤ 31) := by
  classical
  intro joined
  refine ⟨H, ?_⟩
  intro ends demand
  have ex (i) : ends i X = xCount (H i) := by
    simp only [ends, xCount, xMem]
  have ey (i) : ends i Y = yCount (H i) := by
    simp only [ends, yCount, yMem]
  have hX (i) : ends i X = 2 := (ex i).trans (hv i).2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨hinv, h63, h62, hx, hy, _, cy, hD, hg⟩ := hv i
    refine ⟨fun v => (hinv v).1, fun v => (hinv v).2, h63, h62,
      Or.inr ⟨hX i, (ey i).trans cy⟩, ?_, ?_, allJoined _ _ hD, fun d => allJoined _ _ (hg d)⟩
    · intro x y hxy
      have hm := (xMem (H i (X x))).mp ⟨y, hxy⟩
      rcases hx x hm with h | h
      · exact Or.inl (sub_eq_iff_eq_add.mpr ((xInj _ _ (hxy.symm.trans h)).trans (add_comm _ _)))
      · exact Or.inr (sub_eq_iff_eq_add.mpr
          ((xInj _ _ (hxy.symm.trans h)).trans (by abel)))
    · intro x y hxy
      have hm := (yMem (H i (Y x))).mp ⟨y, hxy⟩
      rcases hy x hm.1 hm.2 with h | h
      · exact Or.inl (sub_eq_iff_eq_add.mpr ((yInj _ _ (hxy.symm.trans h)).trans (add_comm _ _)))
      · exact Or.inr (sub_eq_iff_eq_add.mpr
          ((yInj _ _ (hxy.symm.trans h)).trans (by abel)))
  · simp [hX]
  · intro d
    have heq : demand d = ∑ i, countDiff (H i) d := by
      unfold demand
      rw [Finset.card_filter, Fintype.sum_prod_type]
      rfl
    rw [heq]
    exact hd d

def r0 : Row := ![63,51,43,37,53,50,31,57,58,54,44,40,32,24,39,38,41,33,46,47,35,49,45,61,13,52,36,34,56,48,59,6,12,17,27,20,26,3,15,14,11,16,62,2,10,22,18,19,29,21,5,1,25,4,9,60,28,7,8,30,55,23,42,0]
set_option maxHeartbeats 12000000 in
theorem vr0 : valid r0 := by unfold valid; decide +kernel

def r1 : Row := ![63,37,57,52,50,31,59,36,53,32,21,45,34,47,46,48,58,49,60,61,40,10,42,38,51,43,56,35,41,54,33,5,9,30,12,27,7,1,23,44,20,28,22,25,39,11,14,13,15,17,4,24,3,8,29,62,26,2,16,6,18,19,55,0]
set_option maxHeartbeats 12000000 in
theorem vr1 : valid r1 := by unfold valid; decide +kernel

def r2 : Row := ![63,49,48,51,43,55,35,42,34,20,56,46,32,57,52,54,61,37,45,44,9,53,60,33,47,50,59,38,58,39,31,30,12,23,8,6,41,17,27,29,62,36,7,4,19,18,11,24,2,1,25,3,14,21,15,5,10,13,28,26,22,16,40,0]
set_option maxHeartbeats 12000000 in
theorem vr2 : valid r2 := by unfold valid; decide +kernel

def r3 : Row := ![63,48,32,57,49,51,55,18,37,39,44,52,50,58,47,42,61,34,7,53,45,60,35,46,59,43,40,56,38,31,54,29,2,62,17,22,41,8,28,9,26,36,15,25,10,20,23,14,1,4,12,5,11,19,30,6,27,3,13,24,21,16,33,0]
set_option maxHeartbeats 12000000 in
theorem vr3 : valid r3 := by unfold valid; decide +kernel

def r4 : Row := ![63,48,32,57,47,40,61,18,44,50,58,54,51,37,39,53,52,34,7,45,55,56,35,59,60,49,38,42,46,31,43,29,2,62,17,22,41,13,26,14,5,36,27,30,8,19,28,4,1,25,9,12,16,15,11,20,21,3,10,23,24,6,33,0]
set_option maxHeartbeats 12000000 in
theorem vr4 : valid r4 := by unfold valid; decide +kernel

def r5 : Row := ![63,44,50,35,49,59,52,51,34,31,39,56,40,46,25,55,33,42,53,38,43,47,61,57,54,14,60,45,41,58,48,9,37,16,8,3,62,32,19,10,12,28,17,20,1,27,13,21,30,4,2,7,6,18,24,15,11,23,29,5,26,22,36,0]
set_option maxHeartbeats 12000000 in
theorem vr5 : valid r5 := by unfold valid; decide +kernel

def r6 : Row := ![63,52,32,50,37,53,36,56,35,60,46,55,40,39,42,61,34,28,44,31,58,41,45,48,59,43,49,57,17,51,47,19,2,38,16,8,6,4,33,13,12,21,14,25,18,22,10,30,23,26,3,29,1,5,62,11,7,27,20,24,9,15,54,0]
set_option maxHeartbeats 12000000 in
theorem vr6 : valid r6 := by unfold valid; decide +kernel

def r7 : Row := ![63,31,59,32,55,51,54,58,19,52,40,43,37,61,53,41,57,49,46,8,34,60,42,36,48,35,56,50,44,39,45,1,3,38,20,25,23,12,33,29,10,15,22,11,28,30,18,62,24,17,27,5,9,14,6,4,26,16,7,2,21,13,47,0]
set_option maxHeartbeats 12000000 in
theorem vr7 : valid r7 := by unfold valid; decide +kernel

def r8 : Row := ![63,47,52,60,39,51,41,27,40,44,59,56,50,37,48,45,35,49,58,36,53,54,31,57,46,61,34,7,42,32,43,22,29,38,26,16,19,13,33,4,8,6,28,30,9,15,24,1,14,17,12,5,2,20,21,62,11,23,18,10,3,25,55,0]
set_option maxHeartbeats 12000000 in
theorem vr8 : valid r8 := by unfold valid; decide +kernel

def r9 : Row := ![63,44,32,14,33,37,57,60,35,54,40,58,39,53,3,34,48,36,61,38,46,59,50,51,56,52,49,31,41,55,45,27,2,4,15,8,17,5,19,12,10,28,47,62,1,30,20,42,16,26,22,23,25,13,9,29,24,6,11,21,7,18,43,0]
set_option maxHeartbeats 12000000 in
theorem vr9 : valid r9 := by unfold valid; decide +kernel

def r10 : Row := ![63,31,60,14,32,43,35,34,52,33,61,56,57,47,3,44,41,42,37,36,39,40,49,50,54,58,46,59,55,45,38,1,4,9,7,6,19,18,30,20,21,16,17,5,15,29,26,13,53,22,23,62,8,48,24,28,11,12,25,27,2,10,51,0]
set_option maxHeartbeats 12000000 in
theorem vr10 : valid r10 := by unfold valid; decide +kernel

def r11 : Row := ![63,60,40,54,24,45,32,39,55,48,42,47,38,61,44,50,51,57,58,43,31,56,35,37,4,34,52,59,33,53,49,20,6,28,25,22,41,23,12,7,2,36,10,19,14,5,62,11,9,30,15,16,26,29,3,8,21,17,18,27,1,13,46,0]
set_option maxHeartbeats 12000000 in
theorem vr11 : valid r11 := by unfold valid; decide +kernel

def r12 : Row := ![63,45,50,42,52,31,61,36,54,32,21,37,34,59,49,43,35,58,41,60,53,10,46,38,51,40,56,47,57,48,33,5,9,30,12,16,7,11,23,44,25,18,3,15,39,1,22,27,29,14,2,24,4,20,8,62,26,28,17,13,19,6,55,0]
set_option maxHeartbeats 12000000 in
theorem vr12 : valid r12 := by unfold valid; decide +kernel

def r13 : Row := ![63,48,37,44,57,52,46,55,28,58,60,50,45,49,39,31,32,43,40,38,33,61,34,59,53,47,36,35,8,54,41,15,16,20,22,27,26,2,19,14,18,30,62,17,3,12,6,25,1,13,11,56,5,24,29,7,51,4,9,23,10,21,42,0]
set_option maxHeartbeats 12000000 in
theorem vr13 : valid r13 := by unfold valid; decide +kernel

def r14 : Row := ![63,33,35,32,31,49,36,40,37,50,55,54,39,57,53,26,38,44,34,59,47,45,61,52,56,42,15,51,46,41,58,4,3,1,18,2,6,8,16,12,7,29,25,48,17,21,28,20,43,5,9,27,23,14,11,10,24,13,30,19,62,22,60,0]
set_option maxHeartbeats 12000000 in
theorem vr14 : valid r14 := by unfold valid; decide +kernel

def r15 : Row := ![63,21,32,43,61,44,40,48,47,41,57,51,55,35,36,53,58,59,33,52,38,1,49,46,50,42,31,45,54,39,37,26,2,18,60,13,14,30,20,29,6,9,25,3,5,27,23,8,7,22,24,11,19,15,28,12,62,10,16,17,34,4,56,0]
set_option maxHeartbeats 12000000 in
theorem vr15 : valid r15 := by unfold valid; decide +kernel

def r16 : Row := ![63,31,34,50,44,51,26,47,36,35,38,59,46,55,43,39,60,49,58,52,42,48,45,41,54,37,6,40,33,32,53,1,29,28,2,9,8,25,10,15,27,23,20,14,4,22,12,7,21,17,3,5,19,30,24,13,61,62,18,11,16,56,57,0]
set_option maxHeartbeats 12000000 in
theorem vr16 : valid r16 := by unfold valid; decide +kernel

def r17 : Row := ![63,45,22,43,60,46,54,53,51,49,61,50,57,59,41,37,42,47,32,33,44,40,2,39,34,48,56,52,55,58,38,36,18,19,24,62,31,15,30,23,21,14,16,3,20,1,5,17,25,9,11,8,27,7,6,28,26,12,29,13,4,10,35,0]
set_option maxHeartbeats 12000000 in
theorem vr17 : valid r17 := by unfold valid; decide +kernel

def r18 : Row := ![63,36,60,23,32,40,55,39,52,33,56,54,48,38,42,50,61,51,34,43,44,45,41,3,46,47,59,49,35,53,37,57,4,9,18,28,1,30,13,7,5,22,14,19,20,21,24,25,12,27,15,17,8,29,11,6,10,31,62,26,2,16,58,0]
set_option maxHeartbeats 12000000 in
theorem vr18 : valid r18 := by unfold valid; decide +kernel

def r19 : Row := ![63,54,31,41,53,40,26,56,61,52,42,49,57,37,59,48,36,55,60,32,45,33,58,35,34,47,6,43,39,44,38,2,19,21,24,23,16,13,30,28,5,3,10,27,29,20,51,25,15,11,62,46,9,4,1,17,7,12,22,14,18,8,50,0]
set_option maxHeartbeats 12000000 in
theorem vr19 : valid r19 := by unfold valid; decide +kernel

def r20 : Row := ![63,56,22,45,37,46,32,55,31,39,53,44,52,51,49,57,41,61,58,43,40,38,2,34,35,36,60,47,48,42,50,8,6,59,23,24,25,4,21,9,20,16,29,19,11,3,5,27,28,14,30,13,12,10,62,7,1,15,18,33,26,17,54,0]
set_option maxHeartbeats 12000000 in
theorem vr20 : valid r20 := by unfold valid; decide +kernel

def r21 : Row := ![63,55,44,36,60,32,26,43,58,41,53,37,48,49,54,50,38,40,34,31,35,45,57,56,52,47,6,46,39,61,42,19,5,59,18,20,3,11,16,28,17,9,30,7,2,21,27,25,12,13,15,62,24,10,14,1,23,22,8,33,4,29,51,0]
set_option maxHeartbeats 12000000 in
theorem vr21 : valid r21 := by unfold valid; decide +kernel

def r22 : Row := ![63,46,48,36,40,25,59,42,34,57,44,47,39,55,52,51,58,53,32,49,43,33,60,56,31,5,37,54,38,41,45,24,18,21,8,61,3,26,28,12,4,29,7,20,10,30,1,11,2,19,62,15,14,17,27,13,23,9,16,6,22,35,50,0]
set_option maxHeartbeats 12000000 in
theorem vr22 : valid r22 := by unfold valid; decide +kernel

def r23 : Row := ![63,45,36,42,15,61,55,35,44,37,49,43,59,51,52,4,40,57,56,60,54,48,39,50,58,47,31,53,32,34,41,26,28,38,29,7,2,9,33,22,16,30,3,11,8,1,62,25,21,10,23,13,14,27,20,6,18,17,24,12,19,5,46,0]
set_option maxHeartbeats 12000000 in
theorem vr23 : valid r23 := by unfold valid; decide +kernel

def r24 : Row := ![63,21,32,43,58,44,53,48,42,51,45,50,35,59,36,39,49,37,41,52,47,1,55,57,40,61,31,38,46,54,33,26,2,30,60,12,14,17,27,15,24,18,8,3,5,10,28,20,7,16,11,9,19,6,29,22,62,23,4,13,34,25,56,0]
set_option maxHeartbeats 12000000 in
theorem vr24 : valid r24 := by unfold valid; decide +kernel

def r25 : Row := ![63,51,43,48,36,47,31,53,57,41,38,39,32,24,52,56,45,33,50,37,44,59,49,58,13,61,54,34,40,46,35,6,12,17,27,30,4,19,10,11,28,9,62,2,20,16,29,5,3,22,18,1,14,7,26,60,15,8,23,21,55,25,42,0]
set_option maxHeartbeats 12000000 in
theorem vr25 : valid r25 := by unfold valid; decide +kernel

def H : Fin 30 → Row := ![r0,r1,r2,r3,r4,r5,r6,r5,r7,r8,r9,r10,r11,r12,r13,r0,r14,r15,r16,r17,r18,r19,r20,r21,r22,r20,r23,r24,r13,r25]

set_option maxHeartbeats 12000000 in
theorem allValid : ∀ i, valid (H i) := by
  intro i
  fin_cases i
  · exact vr0
  · exact vr1
  · exact vr2
  · exact vr3
  · exact vr4
  · exact vr5
  · exact vr6
  · exact vr5
  · exact vr7
  · exact vr8
  · exact vr9
  · exact vr10
  · exact vr11
  · exact vr12
  · exact vr13
  · exact vr0
  · exact vr14
  · exact vr15
  · exact vr16
  · exact vr17
  · exact vr18
  · exact vr19
  · exact vr20
  · exact vr21
  · exact vr22
  · exact vr20
  · exact vr23
  · exact vr24
  · exact vr13
  · exact vr25

set_option maxHeartbeats 12000000 in
theorem countBounds : ∀ d : ZMod 31,
    if d = 0 ∨ d = 6 ∨ d = 21 then (∑ i, countDiff (H i) d) = 0
    else 3 ≤ (∑ i, countDiff (H i) d) ∧ (∑ i, countDiff (H i) d) ≤ 31 := by
  decide +kernel

end K64Inventory

theorem Conjectures.PerfectFactorsSixtyFour.NormalizedOrbitInventory : (by
    classical
    exact
      let X := fun i : ZMod 31 => Fin.ofNat 64 i.val
      let Y := fun i : ZMod 31 => Fin.ofNat 64 (31 + i.val)
      let tr := fun (d : ZMod 31) (v : Fin 64) =>
        if v.val < 31 then X ((v.val : ZMod 31) + d)
        else if v.val < 62 then Y ((v.val : ZMod 31) + d) else v
      let D : Fin 64 → Fin 64 := ![31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,63,62]
      let G : Fin 64 → Fin 64 := ![62,18,4,40,2,9,24,10,17,5,7,30,22,28,35,20,23,8,1,25,15,29,12,16,6,19,27,26,13,21,11,34,44,42,31,14,47,43,48,54,3,59,33,37,32,52,60,36,38,51,58,49,45,63,39,56,55,61,50,41,46,57,0,53]
      let shifted := fun (d : ZMod 31) (v : Fin 64) => tr d (G (tr (-d) v))
      let joined := fun f g : Fin 64 → Fin 64 =>
        ∀ c : Fin 64 → Bool, (∀ v, c (f v) = c v) → (∀ v, c (g v) = c v) →
          ∀ u v, c u = c v
      ∃ H : Fin 30 → Fin 64 → Fin 64,
        let ends := fun (i : Fin 30) (L : ZMod 31 → Fin 64) =>
          (Finset.univ.filter (fun x : ZMod 31 => ∃ y, H i (L x) = L y)).card
        let demand := fun d : ZMod 31 =>
          (Finset.univ.filter (fun z : Fin 30 × ZMod 31 =>
            H z.1 (X z.2) = Y (z.2 + d))).card
        (∀ i, Function.Involutive (H i) ∧ (∀ v, H i v ≠ v) ∧
          H i 63 = X 0 ∧ (∃ t, H i 62 = Y t) ∧
          ((ends i X = 0 ∧ ends i Y = 0) ∨ (ends i X = 2 ∧ ends i Y = 2)) ∧
          (∀ x y, H i (X x) = X y → y - x = 11 ∨ y - x = -11) ∧
          (∀ x y, H i (Y x) = Y y → y - x = 5 ∨ y - x = -5) ∧
          joined (H i) D ∧ ∀ d, joined (H i) (shifted d)) ∧
        (Finset.univ.filter (fun i : Fin 30 => ends i X = 0)).card ≤ 1 ∧
        ∀ d : ZMod 31, if d = 0 ∨ d = 6 ∨ d = 21 then demand d = 0
          else 3 ≤ demand d ∧ demand d ≤ 31) := by
  exact K64Inventory.fromRows K64Inventory.H K64Inventory.allValid K64Inventory.countBounds
