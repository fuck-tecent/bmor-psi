import Conjectures.MolsTen.UuTargetKleinFour.Witness

namespace KTen.Front
namespace Recolor

def valAt (g : Packed) (t i e : Nat) : Nat :=
  let b := canonical g.2.1 g.2.2 e
  if (pm g.1 (chosen g t i 0)).testBit b then 0
  else if (pm g.1 (chosen g t i 1)).testBit b then 1
  else if (pm g.1 (chosen g t i 2)).testBit b then 2
  else if (pm g.1 (chosen g t i 3)).testBit b then 3
  else 4

theorem valAt_eq (g : Packed) (t i : Nat) (c : Edge → Nat) (hw : Witness g t i c) (e : Edge) :
    valAt g t i (index e) = c e := by
  have h0 : (pm g.1 (chosen g t i 0)).testBit (index (key g e)) = true ↔ c e = 0 :=
    (hw.paints 0 e).symm
  have h1 : (pm g.1 (chosen g t i 1)).testBit (index (key g e)) = true ↔ c e = 1 :=
    (hw.paints 1 e).symm
  have h2 : (pm g.1 (chosen g t i 2)).testBit (index (key g e)) = true ↔ c e = 2 :=
    (hw.paints 2 e).symm
  have h3 : (pm g.1 (chosen g t i 3)).testBit (index (key g e)) = true ↔ c e = 3 :=
    (hw.paints 3 e).symm
  simp only [valAt, canon_index, h0, h1, h2, h3]
  have hb := hw.colorBound e
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem valAt_small (g : Packed) (t i e : Nat) : valAt g t i e < 8 := by
  simp only [valAt]
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem pack_word {xs : List Nat} (hp : ∀ x ∈ xs, x < 8)
    {e v : Nat} (he : xs[e]? = some v) :
    (Gate.packD 3 xs >>> (3 * e)) &&& 7 = v := by
  have hv := hp v (List.mem_of_getElem? he)
  have hpow : (7 : Nat) = 2 ^ 3 - 1 := by decide
  rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mul_comm 3 e]
  by_cases hh : j < 3
  · simp only [hh, decide_true, Bool.true_and]
    exact Gate.pack_bit 3 (fun x hx => hp x hx) he j hh
  · have h' : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 3 ≤ j)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv h')]
    simp [hh]

end Recolor

def recolor (g : Packed) (t i : Nat) : Nat :=
  Gate.packD 3 ((List.range 36).map (Recolor.valAt g t i))

theorem recolor_sound (g : Packed) (t i : Nat) (c : Edge → Nat)
    (hw : Witness g t i c) : edgeAt (recolor g t i) = c := by
  funext e
  let xs := (List.range 36).map (Recolor.valAt g t i)
  have hxs : ∀ x ∈ xs, x < 8 := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact Recolor.valAt_small g t i j
  have he : xs[index e]? = some (Recolor.valAt g t i (index e)) := by
    simp [xs,index_lt]
  change (Gate.packD 3 xs >>> (3 * index e)) &&& 7 = c e
  rw [Recolor.pack_word hxs he, Recolor.valAt_eq g t i c hw]

end KTen.Front

