import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

namespace SevenCert

def parts0 : List (List (List (Fin 7))) :=
  [[[0,1],[2,3],[4,5,6]],
   [[0,1],[2,3,4],[5,6]],
   [[0,1],[2,3,4,5,6]],
   [[0,1],[2,3,5],[4,6]],
   [[0,1],[2,3,6],[4,5]],
   [[0,1],[2,4],[3,5,6]],
   [[0,1],[2,4,5],[3,6]],
   [[0,1],[2,4,6],[3,5]]]

def parts1 : List (List (List (Fin 7))) :=
  [[[0,1],[2,5],[3,4,6]],
   [[0,1],[2,5,6],[3,4]],
   [[0,1],[2,6],[3,4,5]],
   [[0,1,2],[3,4],[5,6]],
   [[0,1,2],[3,4,5,6]],
   [[0,1,2],[3,5],[4,6]],
   [[0,1,2],[3,6],[4,5]],
   [[0,1,2,3],[4,5,6]]]

def parts2 : List (List (List (Fin 7))) :=
  [[[0,1,2,3,4],[5,6]],
   [[0,1,2,3,4,5,6]],
   [[0,1,2,3,5],[4,6]],
   [[0,1,2,3,6],[4,5]],
   [[0,1,2,4],[3,5,6]],
   [[0,1,2,4,5],[3,6]],
   [[0,1,2,4,6],[3,5]],
   [[0,1,2,5],[3,4,6]]]

def parts3 : List (List (List (Fin 7))) :=
  [[[0,1,2,5,6],[3,4]],
   [[0,1,2,6],[3,4,5]],
   [[0,1,3],[2,4],[5,6]],
   [[0,1,3],[2,4,5,6]],
   [[0,1,3],[2,5],[4,6]],
   [[0,1,3],[2,6],[4,5]],
   [[0,1,3,4],[2,5,6]],
   [[0,1,3,4,5],[2,6]]]

def parts4 : List (List (List (Fin 7))) :=
  [[[0,1,3,4,6],[2,5]],
   [[0,1,3,5],[2,4,6]],
   [[0,1,3,5,6],[2,4]],
   [[0,1,3,6],[2,4,5]],
   [[0,1,4],[2,3],[5,6]],
   [[0,1,4],[2,3,5,6]],
   [[0,1,4],[2,5],[3,6]],
   [[0,1,4],[2,6],[3,5]]]

def parts5 : List (List (List (Fin 7))) :=
  [[[0,1,4,5],[2,3,6]],
   [[0,1,4,5,6],[2,3]],
   [[0,1,4,6],[2,3,5]],
   [[0,1,5],[2,3],[4,6]],
   [[0,1,5],[2,3,4,6]],
   [[0,1,5],[2,4],[3,6]],
   [[0,1,5],[2,6],[3,4]],
   [[0,1,5,6],[2,3,4]]]

def parts6 : List (List (List (Fin 7))) :=
  [[[0,1,6],[2,3],[4,5]],
   [[0,1,6],[2,3,4,5]],
   [[0,1,6],[2,4],[3,5]],
   [[0,1,6],[2,5],[3,4]],
   [[0,2],[1,3],[4,5,6]],
   [[0,2],[1,3,4],[5,6]],
   [[0,2],[1,3,4,5,6]],
   [[0,2],[1,3,5],[4,6]]]

def parts7 : List (List (List (Fin 7))) :=
  [[[0,2],[1,3,6],[4,5]],
   [[0,2],[1,4],[3,5,6]],
   [[0,2],[1,4,5],[3,6]],
   [[0,2],[1,4,6],[3,5]],
   [[0,2],[1,5],[3,4,6]],
   [[0,2],[1,5,6],[3,4]],
   [[0,2],[1,6],[3,4,5]],
   [[0,2,3],[1,4],[5,6]]]

def parts8 : List (List (List (Fin 7))) :=
  [[[0,2,3],[1,4,5,6]],
   [[0,2,3],[1,5],[4,6]],
   [[0,2,3],[1,6],[4,5]],
   [[0,2,3,4],[1,5,6]],
   [[0,2,3,4,5],[1,6]],
   [[0,2,3,4,6],[1,5]],
   [[0,2,3,5],[1,4,6]],
   [[0,2,3,5,6],[1,4]]]

def parts9 : List (List (List (Fin 7))) :=
  [[[0,2,3,6],[1,4,5]],
   [[0,2,4],[1,3],[5,6]],
   [[0,2,4],[1,3,5,6]],
   [[0,2,4],[1,5],[3,6]],
   [[0,2,4],[1,6],[3,5]],
   [[0,2,4,5],[1,3,6]],
   [[0,2,4,5,6],[1,3]],
   [[0,2,4,6],[1,3,5]]]

def parts10 : List (List (List (Fin 7))) :=
  [[[0,2,5],[1,3],[4,6]],
   [[0,2,5],[1,3,4,6]],
   [[0,2,5],[1,4],[3,6]],
   [[0,2,5],[1,6],[3,4]],
   [[0,2,5,6],[1,3,4]],
   [[0,2,6],[1,3],[4,5]],
   [[0,2,6],[1,3,4,5]],
   [[0,2,6],[1,4],[3,5]]]

def parts11 : List (List (List (Fin 7))) :=
  [[[0,2,6],[1,5],[3,4]],
   [[0,3],[1,2],[4,5,6]],
   [[0,3],[1,2,4],[5,6]],
   [[0,3],[1,2,4,5,6]],
   [[0,3],[1,2,5],[4,6]],
   [[0,3],[1,2,6],[4,5]],
   [[0,3],[1,4],[2,5,6]],
   [[0,3],[1,4,5],[2,6]]]

def parts12 : List (List (List (Fin 7))) :=
  [[[0,3],[1,4,6],[2,5]],
   [[0,3],[1,5],[2,4,6]],
   [[0,3],[1,5,6],[2,4]],
   [[0,3],[1,6],[2,4,5]],
   [[0,3,4],[1,2],[5,6]],
   [[0,3,4],[1,2,5,6]],
   [[0,3,4],[1,5],[2,6]],
   [[0,3,4],[1,6],[2,5]]]

def parts13 : List (List (List (Fin 7))) :=
  [[[0,3,4,5],[1,2,6]],
   [[0,3,4,5,6],[1,2]],
   [[0,3,4,6],[1,2,5]],
   [[0,3,5],[1,2],[4,6]],
   [[0,3,5],[1,2,4,6]],
   [[0,3,5],[1,4],[2,6]],
   [[0,3,5],[1,6],[2,4]],
   [[0,3,5,6],[1,2,4]]]

def parts14 : List (List (List (Fin 7))) :=
  [[[0,3,6],[1,2],[4,5]],
   [[0,3,6],[1,2,4,5]],
   [[0,3,6],[1,4],[2,5]],
   [[0,3,6],[1,5],[2,4]],
   [[0,4],[1,2],[3,5,6]],
   [[0,4],[1,2,3],[5,6]],
   [[0,4],[1,2,3,5,6]],
   [[0,4],[1,2,5],[3,6]]]

def parts15 : List (List (List (Fin 7))) :=
  [[[0,4],[1,2,6],[3,5]],
   [[0,4],[1,3],[2,5,6]],
   [[0,4],[1,3,5],[2,6]],
   [[0,4],[1,3,6],[2,5]],
   [[0,4],[1,5],[2,3,6]],
   [[0,4],[1,5,6],[2,3]],
   [[0,4],[1,6],[2,3,5]],
   [[0,4,5],[1,2],[3,6]]]

def parts16 : List (List (List (Fin 7))) :=
  [[[0,4,5],[1,2,3,6]],
   [[0,4,5],[1,3],[2,6]],
   [[0,4,5],[1,6],[2,3]],
   [[0,4,5,6],[1,2,3]],
   [[0,4,6],[1,2],[3,5]],
   [[0,4,6],[1,2,3,5]],
   [[0,4,6],[1,3],[2,5]],
   [[0,4,6],[1,5],[2,3]]]

def parts17 : List (List (List (Fin 7))) :=
  [[[0,5],[1,2],[3,4,6]],
   [[0,5],[1,2,3],[4,6]],
   [[0,5],[1,2,3,4,6]],
   [[0,5],[1,2,4],[3,6]],
   [[0,5],[1,2,6],[3,4]],
   [[0,5],[1,3],[2,4,6]],
   [[0,5],[1,3,4],[2,6]],
   [[0,5],[1,3,6],[2,4]]]

def parts18 : List (List (List (Fin 7))) :=
  [[[0,5],[1,4],[2,3,6]],
   [[0,5],[1,4,6],[2,3]],
   [[0,5],[1,6],[2,3,4]],
   [[0,5,6],[1,2],[3,4]],
   [[0,5,6],[1,2,3,4]],
   [[0,5,6],[1,3],[2,4]],
   [[0,5,6],[1,4],[2,3]],
   [[0,6],[1,2],[3,4,5]]]

def parts19 : List (List (List (Fin 7))) :=
  [[[0,6],[1,2,3],[4,5]],
   [[0,6],[1,2,3,4,5]],
   [[0,6],[1,2,4],[3,5]],
   [[0,6],[1,2,5],[3,4]],
   [[0,6],[1,3],[2,4,5]],
   [[0,6],[1,3,4],[2,5]],
   [[0,6],[1,3,5],[2,4]],
   [[0,6],[1,4],[2,3,5]]]

def parts20 : List (List (List (Fin 7))) :=
  [[[0,6],[1,4,5],[2,3]],
   [[0,6],[1,5],[2,3,4]]]

def partsBlocks : List (List (List (List (Fin 7)))) :=
  [parts0, parts1, parts2, parts3, parts4, parts5, parts6, parts7, parts8, parts9, parts10, parts11, parts12, parts13, parts14, parts15, parts16, parts17, parts18, parts19, parts20]

def parts : List (List (List (Fin 7))) := partsBlocks.flatten

private def sevenDomain : List (Fin 7) := [0,1,2,3,4,5,6]

private def sevenTable (b : Fin 2) (c : Fin 3) (d : Fin 4) (e : Fin 5) (f : Fin 6) (g : Fin 7)
    (i : Fin 7) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => b.castLE (by decide)
  | 2 => c.castLE (by decide)
  | 3 => d.castLE (by decide)
  | 4 => e.castLE (by decide)
  | 5 => f.castLE (by decide)
  | _ => g

private def sevenDecode (r : Fin 7 → Fin 7) : List (List (Fin 7)) :=
  (sevenDomain.filter (fun i => decide (r i = i))).map fun i =>
    sevenDomain.filter (fun j => decide (r j = i))

set_option maxHeartbeats 25000000 in
private theorem sevenCheck :
    ∀ (b : Fin 2) (c : Fin 3) (d : Fin 4) (e : Fin 5) (f : Fin 6) (g : Fin 7),
    let r := sevenTable b c d e f g
    (∀ i, r (r i) = r i) →
    (∀ i, ∃ j, j ≠ i ∧ r j = r i) →
    sevenDecode r ∈ parts := by
  decide +kernel

private theorem sevenCheckAll (r : Fin 7 → Fin 7) (hle : ∀ i, r i ≤ i)
    (hid : ∀ i, r (r i) = r i) (hne : ∀ i, ∃ j, j ≠ i ∧ r j = r i) :
    sevenDecode r ∈ parts := by
  let b : Fin 2 := ⟨(r 1).val, Nat.lt_succ_of_le (hle 1)⟩
  let c : Fin 3 := ⟨(r 2).val, Nat.lt_succ_of_le (hle 2)⟩
  let d : Fin 4 := ⟨(r 3).val, Nat.lt_succ_of_le (hle 3)⟩
  let e : Fin 5 := ⟨(r 4).val, Nat.lt_succ_of_le (hle 4)⟩
  let f : Fin 6 := ⟨(r 5).val, Nat.lt_succ_of_le (hle 5)⟩
  have eq : r = sevenTable b c d e f (r 6) := by
    funext i
    have cases : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
    rcases cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Fin.ext (Nat.eq_zero_of_le_zero (hle 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [eq] at hid hne ⊢
  exact sevenCheck b c d e f (r 6) hid hne

theorem partsCover (P : Finset (Finset (Fin 7)))
    (h : (∀ B ∈ P, 2 ≤ B.card) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      (∀ i : Fin 7, ∃ B ∈ P, i ∈ B)) :
    ∃ t ∈ parts, (t.map List.toFinset).toFinset = P := by
  let B (i : Fin 7) := Classical.choose (h.2.2 i)
  have hB (i : Fin 7) : B i ∈ P := (Classical.choose_spec (h.2.2 i)).1
  have hi (i : Fin 7) : i ∈ B i := (Classical.choose_spec (h.2.2 i)).2
  have unique {C D : Finset (Fin 7)} (hc : C ∈ P) (hd : D ∈ P)
      {x : Fin 7} (hx : x ∈ C) (hy : x ∈ D) : C = D := by
    by_contra hn
    exact Finset.disjoint_left.mp (h.2.1 C hc D hd hn) hx hy
  let r (i : Fin 7) := (B i).min' ⟨i, hi i⟩
  have hm (i : Fin 7) : r i ∈ B i := Finset.min'_mem _ _
  have hle (i : Fin 7) : r i ≤ i := Finset.min'_le (B i) i (hi i)
  have same (j i : Fin 7) : r j = r i ↔ j ∈ B i := by
    constructor
    · intro he
      have eq := unique (hB j) (hB i) (hm j) (he.symm ▸ hm i : r j ∈ B i)
      exact eq ▸ hi j
    · intro hj
      have eq := unique (hB j) (hB i) (hi j) hj
      exact le_antisymm (Finset.min'_le (B j) (r i) (eq.symm ▸ hm i))
        (Finset.min'_le (B i) (r j) (eq ▸ hm j))
  have hid (i : Fin 7) : r (r i) = r i := (same _ _).2 (hm i)
  have hne (i : Fin 7) : ∃ j, j ≠ i ∧ r j = r i := by
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (h.1 (B i) (hB i)) i
    exact ⟨j, hji, (same _ _).2 hj⟩
  have hall : ∀ i : Fin 7, i ∈ sevenDomain := by decide
  have hfiber (i : Fin 7) (hfix : r i = i) :
      (sevenDomain.filter (fun j => decide (r j = i))).toFinset = B i := by
    apply Finset.ext
    intro j
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right (hall j)]
    exact (show r j = i ↔ r j = r i from by rw [hfix]).trans (same j i)
  refine ⟨sevenDecode r, sevenCheckAll r hle hid hne, ?_⟩
  apply Finset.ext
  intro C
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ht
    have hi'' : r i = i := of_decide_eq_true (List.mem_filter.mp hi').2
    rw [hfiber i hi'']
    exact hB i
  · intro hc
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h.1 C hc))
    have hxc := unique (hB x) hc (hi x) hx
    have he := unique (hB (r x)) (hB x) (hi (r x)) (hm x)
    refine ⟨_, List.mem_map.mpr ⟨r x, List.mem_filter.mpr ⟨hall _, decide_eq_true (hid x)⟩, rfl⟩, ?_⟩
    exact (hfiber (r x) (hid x)).trans (he.trans hxc)

end SevenCert


namespace SevenCert

abbrev K := ZMod 5
abbrev Vec := Fin 7 → K
abbrev Row := K × K × K × K × K
abbrev Parts := List (List (Fin 7))

def digits : List K := [1, 2, 3, 4]
def rows : List Row := digits ×ˢ (digits ×ˢ (digits ×ˢ (digits ×ˢ digits)))

def takeRow (a : Vec) : Row := (a 1, a 2, a 3, a 4, a 5)

def lastEntry (x : Row) : K :=
  -(1 + x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2)

def vec (x : Row) : Vec :=
  ![1, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, lastEntry x]

def idx (x : Row) : ℕ :=
  256 * (x.1.val - 1) + 64 * (x.2.1.val - 1) + 16 * (x.2.2.1.val - 1)
    + 4 * (x.2.2.2.1.val - 1) + (x.2.2.2.2.val - 1)

def packed : ℕ := 0xe0c0e0e0c48580e42440e58450e450c0c620e74610e63770e60600c0e0e0c0e584060585578570c0e430c48600c620e4068580c0e480c42600c610e0c5841620c0e81940e8080980e0e0e0c81810c0e4158844e450e440c95570c58880c0e81440e400c92570c44830c0e800c4058820e410c450e0c0e0e0c55450e40440e58628278780e64720c8c800c0e780c74940e62720c80840c0e770c63800c6084780e0e0c0e600c600e0c780e64680e6277850c0e810c0e958c0e9280980e0e0e0c5877580c984e0c58780c77980c584e780e580c45770c600e0c57447258407258980c0e810c4357804857844e410e580c0c608878608377780e60770c85980c0e0c0e0e0e0e0e0e0e0e0e0e0c0e0e0c0e424c0e58560e400c0e520c440e0c0e0e560e4c0c0e550c450e0c0e0e0c56560e0e410c580e0c0e0e0c44450e40550e45680e61770e71620c0e0e0c0e680c610e0e71640c0e0e0c0e780c680e0c690e690e0e0c0e600c770e0c610e62630e74600e0c0e0e0c0e0e0e0e0e0e0e0e0e0e0c4561580c0e440c45600c610e0c5844600e400c44630c680e0c4e5878574161570e0c0e0e0c41400e58450e44550e400c0c640e60750e61720e74620c0e0e0c0e0e540c42740c620e0c58446c585260580e0c0e0e0c49420e40580e404c0e4c0c0c760e6c600e78720e62640c0e0e0c0e584060585669580c0e420c51620c710e0e8485980e0e0e0c96840c0e800c0e820e0e0e0c96850c0e950c0e8c0c0e96960e0e0c0e0e0c0e0e0c0e0e0e0e0e0e0e850c0e980c0e808c0e9295810e0e0e0c440e420c8c580c44800c0e8c0c4258800e400c580e0c0e0e0c48420e40540e43840c0e800c57589840588557520e520c0c0e82920e9481800e0e0e0c95840c0e0e410c480e0c0e0e0c41510e57420e48980c0e800c48588243588057400e550c0c0e91840e8298840e0e0e0c85850c0e4158844e560e440c96580c49810c0e890e0c0e0e0c41400e54400e41580e410c0c0e0e0e0e0e0e0e0e0e0e0c0e0e0c0e424c0e584c0e400c0e400c490e0c0e0e420e540c0e410c510e0c0e0e0c51490e0e68620c82810c0e780c68820c6281780e0e0c0e610c780e0c640e60650e7560820c0e940c0e83800e8098880e0e0e0c0c789778658077780e63680c80800c0e0e0e0c0e620c640e0c650e76780e6460880c0e810c0e88890e9781830e0e0e0c0c65817864886e770e61780c84950c0e628278780e69600c96800c0e780c71910e0c0e0e0c0e0e0e0e0e0e0e0e0e0e0c0c640e62780e68600e77600c0e0e0c0e680e61770e68630c0e0e0c0e610c690e0e61740c0e0e0c0e620c690e0c710e710c0e88820e9884850e0e0e0c98850c0e0e8485980e0e0e0c85840c0e820c0e910e0e0e0c84980c0e880c0e890c0e89910e0e0c0e0e0c0e0e0c0e0e0e0e0e0e0e

def code (x : Row) : ℕ := (packed >>> (8 * idx x)) % 256

def weight (x : Row) : ℤ := ((code x % 32 : ℕ) : ℤ) - 12

def miss (x : Row) : K := ((code x / 32 : ℕ) : K)

def partialSum (a : Vec) (i : Fin 7) : K :=
  ((List.finRange 7).map (fun j : Fin 7 => if j.val < i.val then a j else 0)).sum

def checkPos (x : Row) : Bool :=
  if lastEntry x = 0 then decide (weight x = 0)
  else decide (0 < weight x) ||
    (List.finRange 7).all (fun i => decide (partialSum (vec x) i ≠ miss x))

def zeroBlocks (t : Parts) (x : Row) : Bool :=
  t.all fun b => decide ((b.map (vec x)).sum = 0)

def term (t : Parts) (x : Row) : ℤ :=
  if weight x = 0 then 0 else if zeroBlocks t x then weight x else 0

def checkRow (t : Parts) : Bool :=
  decide ((rows.map (term t)).sum = 0)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem certPos : rows.all checkPos = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows0 : parts0.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows1 : parts1.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows2 : parts2.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows3 : parts3.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows4 : parts4.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows5 : parts5.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows6 : parts6.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows7 : parts7.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows8 : parts8.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows9 : parts9.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows10 : parts10.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows11 : parts11.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows12 : parts12.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows13 : parts13.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows14 : parts14.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows15 : parts15.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows16 : parts16.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows17 : parts17.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows18 : parts18.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows19 : parts19.all checkRow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
private theorem rows20 : parts20.all checkRow = true := by decide +kernel


theorem certRows : parts.all checkRow = true := by
  simp only [parts, partsBlocks, List.flatten_cons, List.flatten_nil,
    List.all_append, List.all_nil, rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11, rows12, rows13, rows14, rows15, rows16, rows17, rows18, rows19, rows20, Bool.and_true]


end SevenCert

namespace SevenCert

abbrev NZ (a : Vec) : Prop :=
  (∀ i : Fin 7, a i ≠ (0 : K)) ∧ (∑ i : Fin 7, a i) = (0 : K)

abbrev prefSum (a : Vec) (i : Fin 7) : K :=
  ∑ j : Fin 7, if j.val < i.val then a j else (0 : K)

abbrev blockOK (P : Finset (Finset (Fin 7))) (a : Vec) : Prop :=
  ∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)


def undo (d : K) : K := d * d * d

def scale (d : K) (a : Vec) : Vec := fun i => d * a i

def normRow (a : Vec) : Row := takeRow (scale (undo (a 0)) a)

def expand (u : K × Row) : Vec := scale u.1 (vec u.2)

abbrev value (P : Finset (Finset (Fin 7))) (a : Vec) : ℤ :=
  if NZ a then weight (normRow a) * (if blockOK P a then (1 : ℤ) else (0 : ℤ)) else 0

theorem digits_mem : ∀ d : K, d ∈ digits ↔ d ≠ 0 := by decide +kernel

theorem rows_nodup : rows.Nodup := by
  have h : digits.Nodup := by decide +kernel
  exact h.product (h.product (h.product (h.product h)))

theorem take_vec (x : Row) : takeRow (vec x) = x := by rfl


theorem first_vec (x : Row) : vec x 0 = 1 := rfl

theorem undo_mul : ∀ d : K, d ≠ 0 → undo d * d = 1 := by decide +kernel
theorem scaled_zero : ∀ d : K, d ≠ 0 → ∀ z : K, d * z = 0 ↔ z = 0 := by decide +kernel
theorem undo_ne : ∀ d : K, d ≠ 0 → undo d ≠ 0 := by decide +kernel

theorem undo_scale (d : K) (hd : d ≠ 0) (a : Vec) :
    scale (undo d) (scale d a) = a := by
  funext i
  change undo d * (d * a i) = a i
  rw [← mul_assoc, undo_mul d hd, one_mul]

theorem scale_undo (d : K) (hd : d ≠ 0) (a : Vec) :
    scale d (scale (undo d) a) = a := by
  funext i
  change d * (undo d * a i) = a i
  rw [← mul_assoc, mul_comm d, undo_mul d hd, one_mul]

theorem first_scale (d : K) (x : Row) : scale d (vec x) 0 = d := by
  change d * vec x 0 = d
  rw [first_vec, mul_one]

theorem norm_scale (d : K) (hd : d ≠ 0) (x : Row) :
    normRow (scale d (vec x)) = x := by
  rw [normRow, first_scale, undo_scale _ hd, take_vec]

theorem scale_nz (d : K) (hd : d ≠ 0) (a : Vec) (ha : NZ a) : NZ (scale d a) := by
  constructor
  · intro i h
    exact ha.1 i ((scaled_zero d hd (a i)).mp h)
  · change (∑ i, d * a i) = 0
    rw [← Finset.mul_sum, ha.2, mul_zero]

theorem scale_pref (d : K) (a : Vec) (i : Fin 7) :
    prefSum (scale d a) i = d * prefSum a i := by
  unfold prefSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val <;> simp [h, scale]

theorem scale_blocks (d : K) (hd : d ≠ 0) (a : Vec) (P : Finset (Finset (Fin 7))) :
    blockOK P (scale d a) ↔ blockOK P a := by
  simp only [blockOK, scale, ← Finset.mul_sum, scaled_zero d hd]


theorem assemble (a : Vec) (ha : NZ a) (h1 : a 0 = 1) : takeRow a ∈ rows ∧ vec (takeRow a) = a := by
  constructor
  · simp only [takeRow, rows, List.mem_product, digits_mem]
    exact ⟨ha.1 _, ha.1 _, ha.1 _, ha.1 _, ha.1 _⟩
  · have hs := ha.2
    rw [Fin.sum_univ_seven, h1] at hs
    funext i
    fin_cases i
    · exact h1.symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs)).symm

theorem lastNZ (x : Row) (hx : x ∈ rows) (h : lastEntry x ≠ 0) : NZ (vec x) := by
  rcases x with ⟨a,b,c,d,e⟩
  simp only [rows, List.mem_product, digits_mem] at hx
  obtain ⟨ha,hb,hc,hd,he⟩ := hx
  constructor
  · intro i
    fin_cases i
    · exact (by decide : (1 : K) ≠ 0)
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact h
  · rw [Fin.sum_univ_seven]
    exact add_neg_cancel (1 + a + b + c + d + e)

theorem posCheck (x : Row) (hx : x ∈ rows) : checkPos x = true :=
  List.all_eq_true.mp certPos x hx



theorem decomp (a : Vec) (ha : NZ a) :
    normRow a ∈ rows ∧ vec (normRow a) = scale (undo (a 0)) a := by
  exact assemble _ (scale_nz _ (undo_ne _ (ha.1 0)) _ ha) (undo_mul _ (ha.1 0))

theorem recover (a : Vec) (ha : NZ a) : expand (a 0, normRow a) = a := by
  change scale (a 0) (vec (normRow a)) = a
  rw [(decomp a ha).2, scale_undo _ (ha.1 0)]

theorem recover_pair (d : K) (hd : d ≠ 0) (x : Row) :
    (expand (d, x) 0, normRow (expand (d, x))) = (d, x) := by
  change (scale d (vec x) 0, normRow (scale d (vec x))) = (d, x)
  rw [first_scale, norm_scale d hd]

theorem soundPos (a : Vec) (ha : NZ a)
    (hp : (Finset.univ.image (prefSum a)).card = 5) :
    (0 : ℤ) < weight (normRow a) := by
  obtain ⟨hx, hv⟩ := decomp a ha
  have h := posCheck _ hx
  have hn : lastEntry (normRow a) ≠ 0 := by
    change vec (normRow a) 6 ≠ 0
    rw [hv]
    exact (scale_nz _ (undo_ne _ (ha.1 0)) _ ha).1 _
  rw [checkPos, ite_eq_right hn, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact h
  · have hall : Finset.univ.image (prefSum a) = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (hp.trans (ZMod.card 5).symm)
    have hc : a 0 * miss (normRow a) ∈ Finset.univ.image (prefSum a) := by
      rw [hall]
      exact Finset.mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
    have hne := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
    rw [hv] at hne
    have he : prefSum (scale (undo (a 0)) a) i = partialSum (scale (undo (a 0)) a) i := by
      unfold prefSum partialSum
      rw [← List.sum_toFinset _ (List.nodup_finRange 7), List.toFinset_finRange]
    rw [scale_pref, hi, ← mul_assoc, undo_mul _ (ha.1 0), one_mul] at he
    exact False.elim (hne he.symm)


theorem noDuplicates : ∀ t ∈ parts, ∀ b ∈ t, b.Nodup := by decide +kernel

theorem zero_iff (t : Parts) (ht : t ∈ parts) (x : Row) :
    zeroBlocks t x = true ↔ blockOK (t.map List.toFinset).toFinset (vec x) := by
  rw [zeroBlocks, List.all_eq_true]
  constructor
  · intro h B hB
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    rw [List.sum_toFinset _ (noDuplicates t ht b hb)]
    exact of_decide_eq_true (h b hb)
  · intro h b hb
    apply decide_eq_true
    rw [← List.sum_toFinset _ (noDuplicates t ht b hb)]
    exact h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩))



theorem value_eq (t : Parts) (ht : t ∈ parts) (d : K) (hd : d ≠ 0) (x : Row) (hx : x ∈ rows) :
    value (t.map List.toFinset).toFinset (scale d (vec x)) = term t x := by
  unfold value term
  rw [norm_scale d hd]
  by_cases hw : weight x = 0
  · simp [hw]
  · have hlast : lastEntry x ≠ 0 := by
      intro h0
      have h := posCheck x hx
      rw [checkPos, ite_eq_left h0] at h
      exact hw (of_decide_eq_true h)
    rw [ite_eq_left (scale_nz d hd _ (lastNZ x hx hlast)), ite_eq_right hw]
    have hz := (zero_iff t ht x).trans (scale_blocks d hd (vec x) _).symm
    by_cases hb : zeroBlocks t x = true
    · rw [ite_eq_left hb, ite_eq_left (hz.mp hb), mul_one]
    · rw [ite_eq_right hb, ite_eq_right (mt hz.mpr hb), mul_zero]

theorem soundSum (t : Parts) (ht : t ∈ parts) :
    (∑ a : Vec, value (t.map List.toFinset).toFinset a) = (0 : ℤ) := by
  classical
  let f := value (t.map List.toFinset).toFinset
  let R := digits.toFinset ×ˢ rows.toFinset
  have hs : ∀ a ∈ (Finset.univ : Finset Vec), a ∉ R.image expand → f a = 0 := by
    intro a _ hn
    have h : ¬ NZ a := by
      intro ha
      have hm : (a 0, normRow a) ∈ R :=
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ((digits_mem _).mpr (ha.1 0)),
          List.mem_toFinset.mpr (decomp a ha).1⟩
      exact hn (Finset.mem_image.mpr ⟨_,hm,recover a ha⟩)
    exact ite_eq_right h
  have hinj : Set.InjOn expand ↑R := by
    rintro ⟨d,x⟩ hx ⟨e,y⟩ hy h
    have hd := (digits_mem d).mp (List.mem_toFinset.mp (Finset.mem_product.mp hx).1)
    have he := (digits_mem e).mp (List.mem_toFinset.mp (Finset.mem_product.mp hy).1)
    exact (recover_pair d hd x).symm.trans
      ((congrArg (fun a : Vec => (a 0, normRow a)) h).trans (recover_pair e he y))
  change (∑ a, f a) = 0
  rw [← Finset.sum_subset (Finset.subset_univ _) hs, Finset.sum_image hinj]
  unfold R
  rw [Finset.sum_product]
  apply Finset.sum_eq_zero
  intro d hd
  have hn := (digits_mem d).mp (List.mem_toFinset.mp hd)
  refine (Finset.sum_congr rfl (g := term t) (fun x hx =>
    value_eq t ht d hn x (List.mem_toFinset.mp hx))).trans ?_
  rw [List.sum_toFinset _ rows_nodup]
  exact of_decide_eq_true (List.all_eq_true.mp certRows t ht)

end SevenCert


theorem Conjectures.FiveFlow.SevenCycleFarkasCertificate : (by
  classical
  let K : Type := ZMod 5
  let IsPart2 : Finset (Finset (Fin 7)) → Prop := fun P =>
    (∀ B ∈ P, 2 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ i : Fin 7, ∃ B ∈ P, i ∈ B)
  let PartInd : Finset (Finset (Fin 7)) → (Fin 7 → K) → ℤ := fun P a =>
    if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
  let NZ0 : (Fin 7 → K) → Prop := fun a =>
    (∀ i : Fin 7, a i ≠ (0 : K)) ∧ (∑ i : Fin 7, a i) = (0 : K)
  let PrefixCard : (Fin 7 → K) → ℕ := fun a =>
    ((Finset.univ : Finset (Fin 7)).image
      (fun i : Fin 7 => ∑ j : Fin 7, if j.val < i.val then a j else (0 : K))).card
  exact ∃ y : (Fin 7 → K) → ℤ,
    (∀ P : Finset (Finset (Fin 7)), IsPart2 P →
      (∑ a : Fin 7 → K, if NZ0 a then y a * PartInd P a else (0 : ℤ)) = (0 : ℤ)) ∧
    (∀ a : Fin 7 → K, NZ0 a → PrefixCard a = 5 → (0 : ℤ) < y a)) := by
  classical
  intro _ _ _ _ _
  refine ⟨fun a => SevenCert.weight (SevenCert.normRow a), ?_, ?_⟩
  · intro P hp
    obtain ⟨t, ht, rfl⟩ := SevenCert.partsCover P hp
    exact SevenCert.soundSum t ht
  · exact SevenCert.soundPos

