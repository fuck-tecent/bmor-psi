import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

namespace FiveCert

def parts : List (List (List (Fin 6))) :=
  [[[0,1],[2,3,4,5]],
   [[0,1],[2,3],[4,5]],
   [[0,1],[2,4],[3,5]],
   [[0,1],[2,5],[3,4]],
   [[0,1,2],[3,4,5]],
   [[0,1,2,3],[4,5]],
   [[0,1,2,3,4,5]],
   [[0,1,2,4],[3,5]],
   [[0,1,2,5],[3,4]],
   [[0,1,3],[2,4,5]],
   [[0,1,3,4],[2,5]],
   [[0,1,3,5],[2,4]],
   [[0,1,4],[2,3,5]],
   [[0,1,4,5],[2,3]],
   [[0,1,5],[2,3,4]],
   [[0,2],[1,3,4,5]],
   [[0,2],[1,3],[4,5]],
   [[0,2],[1,4],[3,5]],
   [[0,2],[1,5],[3,4]],
   [[0,2,3],[1,4,5]],
   [[0,2,3,4],[1,5]],
   [[0,2,3,5],[1,4]],
   [[0,2,4],[1,3,5]],
   [[0,2,4,5],[1,3]],
   [[0,2,5],[1,3,4]],
   [[0,3],[1,2,4,5]],
   [[0,3],[1,2],[4,5]],
   [[0,3],[1,4],[2,5]],
   [[0,3],[1,5],[2,4]],
   [[0,3,4],[1,2,5]],
   [[0,3,4,5],[1,2]],
   [[0,3,5],[1,2,4]],
   [[0,4],[1,2,3,5]],
   [[0,4],[1,2],[3,5]],
   [[0,4],[1,3],[2,5]],
   [[0,4],[1,5],[2,3]],
   [[0,4,5],[1,2,3]],
   [[0,5],[1,2,3,4]],
   [[0,5],[1,2],[3,4]],
   [[0,5],[1,3],[2,4]],
   [[0,5],[1,4],[2,3]]]

private def sixDomain : List (Fin 6) := [0,1,2,3,4,5]

private def sixTable (b : Fin 2) (c : Fin 3) (d : Fin 4) (e : Fin 5) (f : Fin 6)
    (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 0
  | 1 => b.castLE (by decide)
  | 2 => c.castLE (by decide)
  | 3 => d.castLE (by decide)
  | 4 => e.castLE (by decide)
  | _ => f

private def sixDecode (r : Fin 6 → Fin 6) : List (List (Fin 6)) :=
  (sixDomain.filter (fun i => decide (r i = i))).map fun i =>
    sixDomain.filter (fun j => decide (r j = i))

set_option maxHeartbeats 5000000 in
private theorem sixCheck :
    ∀ (b : Fin 2) (c : Fin 3) (d : Fin 4) (e : Fin 5) (f : Fin 6),
    let r := sixTable b c d e f
    (∀ i, r (r i) = r i) →
    (∀ i, ∃ j, j ≠ i ∧ r j = r i) →
    sixDecode r ∈ parts := by
  decide +kernel

private theorem sixCheckAll (r : Fin 6 → Fin 6) (hle : ∀ i, r i ≤ i)
    (hid : ∀ i, r (r i) = r i) (hne : ∀ i, ∃ j, j ≠ i ∧ r j = r i) :
    sixDecode r ∈ parts := by
  let b : Fin 2 := ⟨(r 1).val, Nat.lt_succ_of_le (hle 1)⟩
  let c : Fin 3 := ⟨(r 2).val, Nat.lt_succ_of_le (hle 2)⟩
  let d : Fin 4 := ⟨(r 3).val, Nat.lt_succ_of_le (hle 3)⟩
  let e : Fin 5 := ⟨(r 4).val, Nat.lt_succ_of_le (hle 4)⟩
  have eq : r = sixTable b c d e (r 5) := by
    funext i
    have cases : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Fin.ext (Nat.eq_zero_of_le_zero (hle 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [eq] at hid hne ⊢
  exact sixCheck b c d e (r 5) hid hne

theorem partsCover (P : Finset (Finset (Fin 6)))
    (h : (∀ B ∈ P, 2 ≤ B.card) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      (∀ i : Fin 6, ∃ B ∈ P, i ∈ B)) :
    ∃ t ∈ parts, (t.map List.toFinset).toFinset = P := by
  let B (i : Fin 6) := Classical.choose (h.2.2 i)
  have hB (i : Fin 6) : B i ∈ P := (Classical.choose_spec (h.2.2 i)).1
  have hi (i : Fin 6) : i ∈ B i := (Classical.choose_spec (h.2.2 i)).2
  have unique {C D : Finset (Fin 6)} (hc : C ∈ P) (hd : D ∈ P)
      {x : Fin 6} (hx : x ∈ C) (hy : x ∈ D) : C = D := by
    by_contra hn
    exact Finset.disjoint_left.mp (h.2.1 C hc D hd hn) hx hy
  let r (i : Fin 6) := (B i).min' ⟨i, hi i⟩
  have hm (i : Fin 6) : r i ∈ B i := Finset.min'_mem _ _
  have hle (i : Fin 6) : r i ≤ i := Finset.min'_le (B i) i (hi i)
  have same (j i : Fin 6) : r j = r i ↔ j ∈ B i := by
    constructor
    · intro he
      have eq := unique (hB j) (hB i) (hm j) (he.symm ▸ hm i : r j ∈ B i)
      exact eq ▸ hi j
    · intro hj
      have eq := unique (hB j) (hB i) (hi j) hj
      exact le_antisymm (Finset.min'_le (B j) (r i) (eq.symm ▸ hm i))
        (Finset.min'_le (B i) (r j) (eq ▸ hm j))
  have hid (i : Fin 6) : r (r i) = r i := (same _ _).2 (hm i)
  have hne (i : Fin 6) : ∃ j, j ≠ i ∧ r j = r i := by
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (h.1 (B i) (hB i)) i
    exact ⟨j, hji, (same _ _).2 hj⟩
  have hall : ∀ i : Fin 6, i ∈ sixDomain := by decide
  have hfiber (i : Fin 6) (hfix : r i = i) :
      (sixDomain.filter (fun j => decide (r j = i))).toFinset = B i := by
    apply Finset.ext
    intro j
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right (hall j)]
    exact (show r j = i ↔ r j = r i from by rw [hfix]).trans (same j i)
  refine ⟨sixDecode r, sixCheckAll r hle hid hne, ?_⟩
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

end FiveCert



namespace FiveCert

abbrev K := ZMod 5
abbrev Vec := Fin 6 → K
abbrev Row := K × K × K × K × K
abbrev Parts := List (List (Fin 6))

def digits : List K := [1, 2, 3, 4]
def rows : List Row := digits ×ˢ (digits ×ˢ (digits ×ˢ (digits ×ˢ digits)))

def takeRow (a : Vec) : Row := (a 0, a 1, a 2, a 3, a 4)

def lastEntry (x : Row) : K :=
  -(x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2)

def vec (x : Row) : Vec :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, lastEntry x]

def idx (x : Row) : ℕ :=
  256 * (x.1.val - 1) + 64 * (x.2.1.val - 1) + 16 * (x.2.2.1.val - 1)
    + 4 * (x.2.2.2.1.val - 1) + (x.2.2.2.2.val - 1)

def packed : ℕ := 0xc41042cb34428b1032c40c84d01134c44c31150d010310434b4832130cc1032cb0d34c42d30ce10320b0d04c438c2106c461b11a6031040c46c36c42cd6c32840cb6c330b0d811b2040c874334b0d811b34835810320b0c41042cb2c42cb10349b5431130d36836040d541b1100d06c36040d54db5536141031040d04c45531134044c30d811b6c46db11b6c31040c42d30ce6c334b0d555b20d3561032c80d540434d2103484c30db11834835820c6c32c40cb5906164db5031100d36036c41258e31041038e00c48c312020a1033620cb8032cd0c48e32c40cb1032c80c41042cb2c48c32cd0c482020d32320b1034c44c38950d38c31230d05231120d31031040d34045531138c31200d35a34168144044c30c48251238e01041038e30c42d00cc10320b0d34c434d2109432cd0d35a334839534b4c30c48e020e3a02c81033230cb4158154c44038d50d08031251032c80d040434d21034d4c30c410420b2c42cb1032040ca4d31134044c31130d310310430b4c32d30cd1032c80d24c411b6838230c47436e30db8dc1040c46c36c40db1186c46db8831200c48e31238e01041030db95d62075d1186038230c43440c860334b0d811b3483588c32cc0c482320e3a020b1030db8dd34e21d2ce6c33630cd62075d11b6c38e00c47036231032cb0c410420b2c43481030db1183083982ce6c32040cb6c46dd1186c31040c46c36842cc6032c40cb6c334a0db11b0c48e02cc3602081033630cb1238e31041038230c48c31232cb1033630c88c328d0c48a02040cb10320b0c41042cb3441130d06c36040d44db5906168c31230d35204158154044c30db81d62075d1187438230c45957504dd5438d50d37836e31031040d34c44d31134c44030db1186c46dd11b6031040c45106d54db5431100d36036044d85431100d26c36c40d54da0c48e31238e31041038e00c44158154c44038d50d58031204c44038d40d38c31220d35631130d31031040d04844d011362071e11b6038e00c47836e311b6c38e30c47036e00da8dd1040c46037440db11b6c461b8031230c48e21258e3104103

def code (x : Row) : ℕ := (packed >>> (6 * idx x)) % 64

def weight (x : Row) : ℤ := ((code x % 8 : ℕ) : ℤ) - 3

def miss (x : Row) : K := ((code x / 8 : ℕ) : K)

def partialSum (a : Vec) (i : Fin 6) : K :=
  ((List.finRange 6).map (fun j : Fin 6 => if j.val < i.val then a j else 0)).sum

def checkPos (x : Row) : Bool :=
  if lastEntry x = 0 then decide (weight x = 0)
  else decide (0 < weight x) ||
    (List.finRange 6).all (fun i => decide (partialSum (vec x) i ≠ miss x))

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
theorem certRows : parts.all checkRow = true := by decide +kernel


abbrev NZ (a : Vec) : Prop :=
  (∀ i : Fin 6, a i ≠ (0 : K)) ∧ (∑ i : Fin 6, a i) = (0 : K)

abbrev prefSum (a : Vec) (i : Fin 6) : K :=
  ∑ j : Fin 6, if j.val < i.val then a j else (0 : K)

abbrev blockOK (P : Finset (Finset (Fin 6))) (a : Vec) : Prop :=
  ∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)

abbrev value (P : Finset (Finset (Fin 6))) (a : Vec) : ℤ :=
  if NZ a then weight (takeRow a) * (if blockOK P a then (1 : ℤ) else (0 : ℤ)) else 0

theorem digits_mem : ∀ d : K, d ∈ digits ↔ d ≠ 0 := by decide +kernel

theorem rows_nodup : rows.Nodup := by
  have h : digits.Nodup := by decide +kernel
  exact h.product (h.product (h.product (h.product h)))

theorem take_vec (x : Row) : takeRow (vec x) = x := by rfl

theorem vec_inj : Function.Injective vec := by
  intro x y h
  exact (take_vec x).symm.trans ((congrArg takeRow h).trans (take_vec y))

theorem assemble (a : Vec) (ha : NZ a) : takeRow a ∈ rows ∧ vec (takeRow a) = a := by
  constructor
  · simp only [takeRow, rows, List.mem_product, digits_mem]
    exact ⟨ha.1 _, ha.1 _, ha.1 _, ha.1 _, ha.1 _⟩
  · have hs := ha.2
    rw [Fin.sum_univ_six] at hs
    funext i
    fin_cases i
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
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact h
  · rw [Fin.sum_univ_six]
    exact add_neg_cancel (a + b + c + d + e)

theorem posCheck (x : Row) (hx : x ∈ rows) : checkPos x = true :=
  List.all_eq_true.mp certPos x hx

theorem soundPos (a : Vec) (ha : NZ a)
    (hp : (Finset.univ.image (prefSum a)).card = 5) :
    (0 : ℤ) < weight (takeRow a) := by
  obtain ⟨hx, hv⟩ := assemble a ha
  have h := posCheck _ hx
  have hn : lastEntry (takeRow a) ≠ 0 := by
    change vec (takeRow a) 5 ≠ 0
    rw [hv]
    exact ha.1 _
  rw [checkPos, ite_eq_right hn, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact h
  · have hall : Finset.univ.image (prefSum a) = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (hp.trans (ZMod.card 5).symm)
    have hc : miss (takeRow a) ∈ Finset.univ.image (prefSum a) := by
      rw [hall]
      exact Finset.mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
    have hne := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
    rw [hv] at hne
    have he : prefSum a i = partialSum a i := by
      unfold prefSum partialSum
      rw [← List.sum_toFinset _ (List.nodup_finRange 6), List.toFinset_finRange]
    exact False.elim (hne (he.symm.trans hi))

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

theorem value_eq (t : Parts) (ht : t ∈ parts) (x : Row) (hx : x ∈ rows) :
    value (t.map List.toFinset).toFinset (vec x) = term t x := by
  unfold value term
  rw [take_vec]
  by_cases hw : weight x = 0
  · simp [hw]
  · have hlast : lastEntry x ≠ 0 := by
      intro h0
      have h := posCheck x hx
      rw [checkPos, ite_eq_left h0] at h
      exact hw (of_decide_eq_true h)
    rw [ite_eq_left (lastNZ x hx hlast), ite_eq_right hw]
    by_cases hb : zeroBlocks t x = true
    · rw [ite_eq_left hb, ite_eq_left ((zero_iff t ht x).mp hb), mul_one]
    · rw [ite_eq_right hb, ite_eq_right (mt (zero_iff t ht x).mpr hb), mul_zero]

theorem soundSum (t : Parts) (ht : t ∈ parts) :
    (∑ a : Vec, value (t.map List.toFinset).toFinset a) = (0 : ℤ) := by
  classical
  let f := value (t.map List.toFinset).toFinset
  have hs : ∀ a ∈ (Finset.univ : Finset Vec), a ∉ rows.toFinset.image vec → f a = 0 := by
    intro a _ hn
    have h : ¬ NZ a := by
      intro ha
      obtain ⟨hx,hv⟩ := assemble a ha
      exact hn (Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hx,hv⟩)
    exact ite_eq_right h
  change (∑ a, f a) = 0
  rw [← Finset.sum_subset (Finset.subset_univ _) hs, Finset.sum_image vec_inj.injOn]
  refine (Finset.sum_congr rfl (g := term t) (fun x hx =>
    value_eq t ht x (List.mem_toFinset.mp hx))).trans ?_
  rw [List.sum_toFinset _ rows_nodup]
  exact of_decide_eq_true (List.all_eq_true.mp certRows t ht)

end FiveCert


theorem Conjectures.FiveFlow.SixCycleFarkasCertificate : (by
  classical
  let K : Type := ZMod 5
  let IsPart2 : Finset (Finset (Fin 6)) → Prop := fun P =>
    (∀ B ∈ P, 2 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ i : Fin 6, ∃ B ∈ P, i ∈ B)
  let PartInd : Finset (Finset (Fin 6)) → (Fin 6 → K) → ℤ := fun P a =>
    if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
  let NZ0 : (Fin 6 → K) → Prop := fun a =>
    (∀ i : Fin 6, a i ≠ (0 : K)) ∧ (∑ i : Fin 6, a i) = (0 : K)
  let PrefixCard : (Fin 6 → K) → ℕ := fun a =>
    ((Finset.univ : Finset (Fin 6)).image
      (fun i : Fin 6 => ∑ j : Fin 6, if j.val < i.val then a j else (0 : K))).card
  exact ∃ y : (Fin 6 → K) → ℤ,
    (∀ P : Finset (Finset (Fin 6)), IsPart2 P →
      (∑ a : Fin 6 → K, if NZ0 a then y a * PartInd P a else (0 : ℤ)) = (0 : ℤ)) ∧
    (∀ a : Fin 6 → K, NZ0 a → PrefixCard a = 5 → (0 : ℤ) < y a)) := by
  classical
  intro _ _ _ _ _
  refine ⟨fun a => FiveCert.weight (FiveCert.takeRow a), ?_, ?_⟩
  · intro P hp
    obtain ⟨t, ht, rfl⟩ := FiveCert.partsCover P hp
    exact FiveCert.soundSum t ht
  · exact FiveCert.soundPos

