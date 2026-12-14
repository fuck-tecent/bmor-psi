import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cubic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Packing

/-!
Page moments for the packed words of PrimePowerAP, wanyank,
Task0ad539d62a93ecfbfe274a9d, be18a54a4, Apache-2.0.
For X = 2^w, a moment S(f) is the sum of f(i) X^i over the page.
If f(0) = 0 then (X - 1) S(f) = f(n) X^n - X S(Δf).
All four sums can be reused across pages of the same lane width.
-/

namespace QuadAP.Cubic

open PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

def P.value (p : P) (i : ℕ) : ℕ := (p.eval i + 2^89).toNat

def P.ok (p : P) (n : ℕ) : Bool :=
  decide (p.a.natAbs + n*(p.b.natAbs + n*(p.c.natAbs + n*p.d.natAbs)) ≤ 2^88)

private theorem bounded (p : P) {n i : ℕ} (ho : p.ok n = true) (hi : i < n) :
    (p.eval i).natAbs ≤ 2^88 := by
  have he : p.a.natAbs + n*(p.b.natAbs + n*(p.c.natAbs + n*p.d.natAbs)) ≤ 2^88 :=
    of_decide_eq_true ho
  have horner (a b : ℤ) : (a + i*b).natAbs ≤ a.natAbs + n*b.natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _
  unfold P.eval
  refine le_trans (horner _ _) (le_trans ?_ he)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (le_trans (horner _ _) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (horner _ _)) _))) _

theorem value_eq (p : P) {n i : ℕ} (ho : p.ok n = true) (hi : i < n) :
    (p.value i : ℤ) - 2^89 = p.eval i := by
  have h := bounded p ho hi
  unfold P.value
  omega

theorem value_fits (p : P) {n : ℕ} (ho : p.ok n = true) : Fits 94 n p.value := by
  intro i hi
  have h := bounded p ho hi
  unfold P.value
  omega

private def advance (w n q d : ℕ) :=
  ((q <<< (w*n)) - (d <<< w)) / ((1 <<< w)-1)

private theorem forward (b : ℕ) (hb : 0 < b) (f g : ℕ → ℕ)
    (h0 : f 0 = 0) (hs : ∀ i, f (i+1) = f i + g i) (n : ℕ) :
    f n * b^n = word b n f * (b-1) + word b n g * b := by
  unfold word
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs, pow_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    calc
      _ = f n * b^n + (f n * b^n * (b-1) + g n * b^n * b) := by
        calc
          _ = f n * b^n * ((b-1)+1) + g n * b^n * b := by
            rw [Nat.sub_add_cancel hb]
            ring
          _ = _ := by ring
      _ = _ := by
        conv_lhs => arg 1; rw [ih]
        ring

private theorem advance_eq {w : ℕ} (hw : 0 < w) (n : ℕ) (f g : ℕ → ℕ)
    (h0 : f 0 = 0) (hs : ∀ i, f (i+1) = f i + g i) :
    advance w n (f n) (packed w n g) = packed w n f := by
  have h : 0 < 2^w-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  rw [advance, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_mul,
    forward (2^w) (Nat.two_pow_pos w) f g h0 hs, Nat.add_sub_cancel, Nat.mul_div_cancel _ h]

private def firstMoment (w n : ℕ) : ℕ :=
  advance w n n (ones w n)

private def secondMoment (w n : ℕ) : ℕ :=
  advance w n (n^2) (2 * firstMoment w n + ones w n)

private def thirdMoment (w n : ℕ) : ℕ :=
  advance w n (n^3) (3 * secondMoment w n + 3 * firstMoment w n + ones w n)

private theorem first_eq {w : ℕ} (hw : 0 < w) (n : ℕ) :
    firstMoment w n = packed w n (fun i => i) := by
  rw [firstMoment, ones_eq _ _ hw]
  exact advance_eq hw n (fun i => i) (fun _ => 1) rfl (fun _ => rfl)

private theorem second_eq {w : ℕ} (hw : 0 < w) (n : ℕ) :
    secondMoment w n = packed w n (fun i => i^2) := by
  rw [secondMoment, first_eq hw, ones_eq _ _ hw, scale_pack, pack_add]
  exact advance_eq hw n (fun i => i^2) (fun i => 2*i+1) rfl (by intro i; ring)

private theorem third_eq {w : ℕ} (hw : 0 < w) (n : ℕ) :
    thirdMoment w n = packed w n (fun i => i^3) := by
  rw [thirdMoment, second_eq hw, first_eq hw, ones_eq _ _ hw, scale_pack, scale_pack, pack_add, pack_add]
  exact advance_eq hw n (fun i => i^3) (fun i => 3*i^2+3*i+1) rfl (by intro i; ring)

private def combine (p : P) (a b c d : ℕ) : ℕ :=
  ((p.a + 2^89) * a + p.b * b + p.c * c + p.d * d).toNat

def P.pack (p : P) (w n : ℕ) : ℕ :=
  let part := cut w n 0
  combine p (part (ones w 2048)) (part (firstMoment w 2048))
    (part (secondMoment w 2048)) (part (thirdMoment w 2048))

private theorem trunc_eq {w n : ℕ} (hw : 96 ≤ w) (hn : n ≤ 2048)
    (f : ℕ → ℕ) (h : ∀ i < 2048, f i ≤ 2048^3) :
    cut w n 0 (packed w 2048 f) = packed w n f := by
  have hfit : Fits w 2048 f := fun i hi =>
    (h i hi).trans_lt (lt_of_lt_of_le (by decide : 2048^3 < 2^96) (Nat.pow_le_pow_right (by decide) hw))
  simpa only [Nat.zero_add] using cut_eq f hfit (s:=0) (len:=n) (by omega)

theorem pack_eq (p : P) {w n : ℕ} (hw : 96 ≤ w) (hn : n ≤ 2048)
    (ho : p.ok n = true) : p.pack w n = packed w n p.value := by
  have wp : 0 < w := by omega
  unfold P.pack
  dsimp only
  rw [ones_eq _ _ wp, first_eq wp, second_eq wp, third_eq wp]
  rw [trunc_eq hw hn _ (fun _ _ => by decide),
    trunc_eq hw hn _ (fun i hi => by dsimp; omega),
    trunc_eq hw hn _ (fun i hi => le_trans (Nat.pow_le_pow_left hi.le 2) (by decide)),
    trunc_eq hw hn _ (fun i hi => Nat.pow_le_pow_left hi.le 3)]
  unfold combine
  have h : ((p.a + 2^89) * (packed w n (fun _ => 1) : ℤ) +
      p.b * (packed w n (fun i => i) : ℤ) + p.c * (packed w n (fun i => i^2) : ℤ) +
      p.d * (packed w n (fun i => i^3) : ℤ)) = (packed w n p.value : ℤ) := by
    simp only [packed, word, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have he := value_eq p ho (Finset.mem_range.mp hi)
    rw [sub_eq_iff_eq_add] at he
    push_cast
    rw [he, P.eval]
    ring
  rw [h, Int.toNat_natCast]

end QuadAP.Cubic
