import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Packing

/-!
A reflected count of sifted points in 64 consecutive positions.  We use the
packed arithmetic of `Task0ad539d62a93ecfbfe274a9d.Packing`.  The idea of
checking discrepancies a page at a time comes from
`Task2ad0eab4fc1ead57a1ac07f4.Sources16` and `.Sources121`.  Here the
periodic words are shifted once per sieve prime.  Six pairs of slices add
all 64 bits in parallel, and one cumulative sum suffices for an entire page.
-/

namespace QuadAP.Words

open Finset PrimePowerAP.WordOps PrimePowerAP.LaneTools

def barred (off len : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => ((ones p (len/p+2)) >>> (off % p)) ||| barred off len ps

def flags (off len : ℕ) (ps : List ℕ) :=
  let m := (1 <<< len)-1
  m ^^^ (m &&& barred off len ps)

def hit (V off i : ℕ) : ℕ := if (off+i).Coprime V then 1 else 0

private theorem marked {len i p : ℕ} (hp : 0 < p) (hi : i < len) (off : ℕ) :
    (((ones p (len / p + 2)) >>> (off % p)).testBit i = true) ↔ p ∣ off+i := by
  let j := off % p + i
  have hle : j/p < len/p + 2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have t := Nat.mod_lt off hp
    have b := Nat.div_add_mod len p
    rw [Nat.add_mul, Nat.mul_comm (len / p) p]
    have h := Nat.mod_lt len hp
    dsimp [j]
    omega
  have bit := word_testBit (fun _ => 1) (fun _ _ => Nat.one_lt_two_pow_iff.mpr hp.ne')
    hle (Nat.mod_lt j hp)
  rw [Nat.testBit_shiftRight, ones_eq _ _ hp, ← show p * (j/p) + j % p = off % p+i from
    Nat.div_add_mod j p, bit, Nat.dvd_iff_mod_eq_zero]
  have em : (off+i) % p = j % p := by
    rw [Nat.add_mod]
    dsimp [j]
    rw [Nat.add_mod (off % p) i, Nat.mod_mod]
  rw [em, show (1:ℕ) = 2^0 by decide, Nat.testBit_two_pow]
  simp [eq_comm]

private theorem barred_spec (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    {len i : ℕ} (hi : i < len) (off : ℕ) :
    (barred off len ps).testBit i = false ↔ (off+i).Coprime ps.prod := by
  induction ps with
  | nil => simp [barred]
  | cons p ps ih =>
    have prime := hp p List.mem_cons_self
    have cp : (off+i).Coprime p ↔ ¬p ∣ off+i := Nat.coprime_comm.trans prime.coprime_iff_not_dvd
    rw [barred, Nat.testBit_or, Bool.or_eq_false_iff, Bool.eq_false_iff, ne_eq, marked prime.pos hi,
      ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)), List.prod_cons,
      Nat.coprime_mul_iff_right, cp]

theorem flags_eq {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (off len : ℕ) :
    flags off len ps = packed 1 len (hit ps.prod off) := by
  have fit : Fits 1 len (hit ps.prod off) := by
    intro i _
    unfold hit
    split <;> decide
  apply word_eq_of_testBit (by decide) _ fit
  · intro i hi j hj
    have key := barred_spec ps hp hi off
    obtain rfl : j=0 := by omega
    simp only [flags, Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.one_mul, Nat.add_zero, hi, decide_true, hit, ← key]
    cases (barred off len ps).testBit i <;> decide
  · intro t ht
    simp only [flags, Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      show ¬t<len by omega, decide_false, Bool.false_and, Bool.false_xor]

def doubles (w n x : ℕ) := slice (2*w) n 0 w x + slice (2*w) n w w x

private theorem doubles_eq {w n : ℕ} (hw : 0 < w) (f : ℕ → ℕ)
    (fit : Fits w (2*n) f) :
    doubles w n (packed w (2*n) f) =
      packed (2*w) n (fun i => f (2*i)+f (2*i+1)) := by
  let g := fun i => f (2*i)+f (2*i+1)*2^w
  have h₁ (i : ℕ) (hi : i<n) := fit (2*i) (by omega)
  have h₂ (i : ℕ) (hi : i<n) := fit (2*i+1) (by omega)
  have gf : Fits (2*w) n g := fun i hi => pair_bound le_rfl (h₁ i hi) (h₂ i hi)
  rw [doubles,pairs w n,slice_eq (by omega) _ _ g gf (by omega),
    slice_eq (by omega) _ _ g gf (by omega),pack_add]
  apply pack_congr
  intro i hi
  dsimp [g]
  rw [add_right_mod,small_mod (h₁ _ hi),Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (h₁ _ hi),zero_add,
    small_mod (h₂ _ hi)]

def count (n x : ℕ) :=
  doubles 32 n (doubles 16 (2*n) (doubles 8 (4*n)
    (doubles 4 (8*n) (doubles 2 (16*n) (doubles 1 (32*n) x)))))

def blocks (w V off i : ℕ) := total (hit V (off+w*i)) w

theorem blocks_le (w V off i : ℕ) : blocks w V off i ≤ w := by
  unfold blocks total
  exact (sum_le_sum (g := fun _ => 1) (fun _ _ => by unfold hit; split <;> simp)).trans
    (by simp)

theorem blocks_total (w V off n : ℕ) :
    total (blocks w V off) n = total (hit V off) (w*n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total at *
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    simp [blocks,total,hit,Nat.add_assoc]

private theorem doubles_blocks {w : ℕ} (hw : 0 < w) (n V off : ℕ) :
    doubles w n (packed w (2*n) (blocks w V off)) = packed (2*w) n (blocks (2*w) V off) := by
  rw [doubles_eq hw _ (fun i _ => (blocks_le _ _ _ i).trans_lt Nat.lt_two_pow_self)]
  apply pack_congr
  intro i _
  unfold blocks total
  rw [show 2*w*i = w*(2*i) by ring, two_mul w, sum_range_add]
  simp [hit, Nat.mul_add,Nat.add_assoc, Nat.mul_comm]

theorem count_eq {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (n off : ℕ) :
    count n (flags off (64*n) ps) = packed 64 n (blocks 64 ps.prod off) := by
  have h : hit ps.prod off = blocks 1 ps.prod off := by
    ext i
    simp only [blocks,total,sum_range_one,hit, Nat.one_mul, Nat.add_zero]
  rw [count, flags_eq hp, h]
  rw [show 64*n=2*(32*n) by omega,doubles_blocks (by decide)]
  rw [show 32*n=2*(16*n) by omega,doubles_blocks (by decide)]
  rw [show 16*n=2*(8*n) by omega,doubles_blocks (by decide)]
  rw [show 8*n=2*(4*n) by omega,doubles_blocks (by decide)]
  rw [show 4*n=2*(2*n) by omega,doubles_blocks (by decide)]
  rw [doubles_blocks (by decide)]

end QuadAP.Words
